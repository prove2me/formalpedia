-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.geometricWeakSignPersistenceBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:41:07.724413+00:00
-- url     : https://prove2.me/submissions/14775a59-451a-4b1c-829b-70da1a676e3a

import Theorems.hex_7f.hex_f5.Thm_Kyprianou_Ch06_geometricProductWalk
import Theorems.hex_2b.hex_72.Thm_Kyprianou_Ch06_discreteGeometricSignPersistence
import Theorems.hex_fe.hex_61.Thm_Kyprianou_Ch06_geometricKillingSurvivalTail
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (q : Real) (hq : 0 < q) (hq1 : q < 1) :
    ∃ r : ENNReal, r ≤ 1 ∧
      r.toReal = Real.exp (-(∑' n : Nat, q^(n+1)/(n+1:Real)*
        (P {w | 0 ≤ S (n+1) w}).toReal)) ∧
      P {w | ∀ j : Nat, 0<j → S j w<0} ≤ r ∧
      ∀ N : Nat, r ≤ P {w | ∀ j : Nat, 0<j → j≤N → S j w<0} +
        ENNReal.ofReal (1-q^N) := by
  let p := 1-q
  have hp : 0<p ∧ p<1 := ⟨by dsimp [p]; linarith,by dsimp [p]; linarith⟩
  let u : unitInterval := ⟨p,hp.1.le,hp.2.le⟩
  let g := geometricMeasure u
  let Q := P.prod g
  obtain ⟨hQ,hmap,hm,hz,hR,hG,hI⟩ :=
    Kyprianou.Ch06.geometricProductWalk P S hS hZero hRect p hp
  let : IsProbabilityMeasure Q := hQ
  let W (n : Nat) (z : Omega × Nat) := S n z.1
  let E : Set (Omega × Nat) := {z | ∀ j : Nat, 0<j → j≤z.2 → S j z.1<0}
  have hD := (Kyprianou.Ch06.discreteGeometricSignPersistence Q W Prod.snd p hp
    hm measurable_snd hz hR hG hI).2
  have he (n : Nat) : Q {z | 0 ≤ W n z} = P {w | 0 ≤ S n w} := by
    change Q (Prod.fst ⁻¹' {w | 0 ≤ S n w}) = _
    rw [← Measure.map_apply measurable_fst (measurableSet_le measurable_const (hS n)),hmap]
  simp_rw [he,show 1-p=q by dsimp [p]; ring] at hD
  have hQE : Q E ≤ 1 := by
    calc
      Q E ≤ Q univ := measure_mono (subset_univ E)
      _ = 1 := measure_univ
  refine ⟨Q E,hQE,hD,?_,?_⟩
  · let A : Set Omega := {w | ∀ j : Nat, 0<j → S j w<0}
    have hSub : A ×ˢ (univ : Set Nat) ⊆ E := by
      intro z hz'
      change ∀ j : Nat, 0<j → j≤z.2 → S j z.1<0
      exact fun j hj _ => hz'.1 j hj
    calc
      P A = Q (A ×ˢ (univ : Set Nat)) := by
        rw [Measure.prod_prod,measure_univ,mul_one]
      _ ≤ Q E := measure_mono hSub
  · intro N
    let A : Set Omega := {w | ∀ j : Nat, 0<j → j≤N → S j w<0}
    let B : Set Nat := {n | n<N}
    have hSub : E ⊆ (A ×ˢ (univ : Set Nat)) ∪ ((univ : Set Omega) ×ˢ B) := by
      intro z hz'
      by_cases h : N ≤ z.2
      · exact Or.inl ⟨fun j hj hjN => hz' j hj (hjN.trans h),mem_univ _⟩
      · exact Or.inr ⟨mem_univ _,lt_of_not_ge h⟩
    have hmass (n : Nat) : g {k | (k : WithTop Nat) = (n : WithTop Nat)} =
        ENNReal.ofReal ((1-q)*q^n) := by
      have he' : {z : Omega × Nat | z.2=n} = (univ : Set Omega) ×ˢ ({n}:Set Nat) := by
        ext z
        simp
      have hg := hG n
      rw [he',Measure.prod_prod,measure_univ,one_mul,show 1-p=q by dsimp [p];ring] at hg
      simpa [p] using hg
    have ht := Kyprianou.Ch06.geometricKillingSurvivalTail g q ⟨hq.le,hq1.le⟩
      (fun n : Nat => (n : WithTop Nat)) (Measurable.of_discrete) hmass N
    have hB : g B = ENNReal.ofReal (1-q^N) := by
      let C : Set Nat := {n | N≤n}
      have hC : MeasurableSet C := MeasurableSet.of_discrete
      have hCt : g C = ENNReal.ofReal (q^N) := by
        convert ht using 2
        ext n
        simp [C]
      have hBC : B = Cᶜ := by ext n; simp [B,C,not_le]
      rw [hBC,measure_compl hC (measure_ne_top _ _),measure_univ,hCt]
      rw [ENNReal.ofReal_sub 1 (pow_nonneg hq.le _),ENNReal.ofReal_one]
    calc
      Q E ≤ Q ((A ×ˢ (univ : Set Nat)) ∪ ((univ : Set Omega) ×ˢ B)) := measure_mono hSub
      _ ≤ Q (A ×ˢ (univ : Set Nat)) + Q ((univ : Set Omega) ×ˢ B) := measure_union_le _ _
      _ = P A + ENNReal.ofReal (1-q^N) := by
        rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul,hB]
