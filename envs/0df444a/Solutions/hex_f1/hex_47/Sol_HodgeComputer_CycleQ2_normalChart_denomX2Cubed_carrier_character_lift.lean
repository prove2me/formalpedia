-- Prove2me | solution 1 for HodgeComputer.CycleQ2.normalChart_denomX2Cubed_carrier_character_lift
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-15T17:51:50.773377+00:00
-- url     : https://prove2.me/submissions/a071ec01-9b8d-42d7-9b30-f35d369b6b02

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter
import Definitions.hex_53.hex_b8.Def_HodgeComputerCycleQ2DenomX2Cubed

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

namespace P2M_f14712ee

open MvPolynomial

section General

variable {σ : Type*} {M : Type*} [AddCommGroup M]

lemma comp_pderiv (w : σ → M) (i : σ) (c : M) (p : MvPolynomial σ ℂ) :
    weightedHomogeneousComponent w c (pderiv i p) =
      pderiv i (weightedHomogeneousComponent w (c + w i) p) := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_pderiv, coeff_pderiv,
    coeff_weightedHomogeneousComponent]
  have hw : Finsupp.weight w (m + Finsupp.single i 1) = Finsupp.weight w m + w i := by
    rw [map_add, Finsupp.weight_single, one_smul]
  rw [hw]
  by_cases h : Finsupp.weight w m = c
  · simp [h]
  · have h' : ¬ Finsupp.weight w m + w i = c + w i := fun h'' => h (add_right_cancel h'')
    simp [h, h']

lemma comp_mul_left (w : σ → M) {a : M} {A : MvPolynomial σ ℂ}
    (hA : IsWeightedHomogeneous w A a) (c : M) (p : MvPolynomial σ ℂ) :
    weightedHomogeneousComponent w c (A * p) = A * weightedHomogeneousComponent w (c - a) p := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_weightedHomogeneousComponent]
    by_cases hu : coeff u A = 0
    · simp [hu]
    · have hwu := hA hu
      have hv : Finsupp.weight w v = c - a := by
        rw [← huv, map_add, hwu] at h
        rw [← h]; abel
      simp [hv]
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_weightedHomogeneousComponent]
    by_cases hu : coeff u A = 0
    · simp [hu]
    · have hwu := hA hu
      have hv : ¬ Finsupp.weight w v = c - a := by
        intro hv
        apply h
        rw [← huv, map_add, hwu, hv]; abel
      simp [hv]

lemma comp_preserves {N : Type*} [AddCommMonoid N] (w : σ → M) (c : M) (v : σ → N) {k : N}
    {p : MvPolynomial σ ℂ} (hp : IsWeightedHomogeneous v p k) :
    IsWeightedHomogeneous v (weightedHomogeneousComponent w c p) k := by
  classical
  intro m hm
  rw [coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm with h
  · exact hp hm
  · exact absurd rfl hm

lemma wh_mul {w : σ → M} {φ ψ : MvPolynomial σ ℂ} {a b c : M}
    (h1 : IsWeightedHomogeneous w φ a) (h2 : IsWeightedHomogeneous w ψ b) (h : a + b = c) :
    IsWeightedHomogeneous w (φ * ψ) c := h ▸ h1.mul h2

lemma wh_add {w : σ → M} {φ ψ : MvPolynomial σ ℂ} {a : M}
    (h1 : IsWeightedHomogeneous w φ a) (h2 : IsWeightedHomogeneous w ψ a) :
    IsWeightedHomogeneous w (φ + ψ) a := h1.add h2

lemma wh_sub {w : σ → M} {φ ψ : MvPolynomial σ ℂ} {a : M}
    (h1 : IsWeightedHomogeneous w φ a) (h2 : IsWeightedHomogeneous w ψ a) :
    IsWeightedHomogeneous w (φ - ψ) a := h1.sub h2

lemma wh_pow {w : σ → M} {φ : MvPolynomial σ ℂ} {a c : M} {k : ℕ}
    (h1 : IsWeightedHomogeneous w φ a) (h : k • a = c) :
    IsWeightedHomogeneous w (φ ^ k) c := h ▸ h1.pow k

lemma wh_X {w : σ → M} {i : σ} {c : M} (h : w i = c) :
    IsWeightedHomogeneous w (X i : MvPolynomial σ ℂ) c := h ▸ isWeightedHomogeneous_X ℂ w i

lemma wh_C {w : σ → M} {r : ℂ} {c : M} (h : 0 = c) :
    IsWeightedHomogeneous w (C r : MvPolynomial σ ℂ) c := h ▸ isWeightedHomogeneous_C w r

lemma wh_pderiv {w : σ → M} {i : σ} {φ : MvPolynomial σ ℂ} {a c : M}
    (h1 : IsWeightedHomogeneous w φ a) (h : a - w i = c) :
    IsWeightedHomogeneous w (pderiv i φ) c := by
  subst h
  intro m hm
  rw [coeff_pderiv] at hm
  have hm' : coeff (m + Finsupp.single i 1) φ ≠ 0 := left_ne_zero_of_mul hm
  have := h1 hm'
  rw [map_add, Finsupp.weight_single, one_smul] at this
  rw [← this]; abel

end General

/-- The mod-6 character weight. -/
def wt : Fin 6 → ZMod 6 := fun i => (sixthRootWeight i : ZMod 6)


lemma hF : IsWeightedHomogeneous wt (F : AmbientPoly 5) 0 := by
  unfold F
  repeat (first
    | (apply wh_pow)
    | (apply wh_sub)
    | (apply wh_add)
    | (apply wh_mul)
    | (apply wh_X)
    | (apply wh_C)
    | rfl
    | decide)

lemma hN : IsWeightedHomogeneous wt (NormalChart.normal (F : AmbientPoly 5)) 4 := by
  unfold NormalChart.normal
  exact wh_pderiv hF (by decide)

lemma hS : IsWeightedHomogeneous wt (denomX2Cubed : AmbientPoly 5) 0 := by
  unfold denomX2Cubed
  repeat (first
    | (apply wh_pow)
    | (apply wh_sub)
    | (apply wh_add)
    | (apply wh_mul)
    | (apply wh_X)
    | (apply wh_C)
    | rfl
    | decide)

lemma hsrc : IsWeightedHomogeneous wt (sparseSource : AmbientPoly 5) 1 := by
  unfold sparseSource
  repeat (first
    | (apply wh_pow)
    | (apply wh_sub)
    | (apply wh_add)
    | (apply wh_mul)
    | (apply wh_X)
    | (apply wh_C)
    | rfl
    | decide)

noncomputable def srcTerm (S5 : AmbientPoly 5) : AmbientPoly 5 := S5 ^ 2 * sparseSource

lemma hSsrc (S5 : AmbientPoly 5) (hS5 : IsWeightedHomogeneous wt S5 0) :
    IsWeightedHomogeneous wt (srcTerm S5) 1 :=
  wh_mul (wh_pow hS5 rfl) hsrc (by decide)

lemma hF2 : IsWeightedHomogeneous wt ((F : AmbientPoly 5) ^ 2) 0 :=
  wh_pow hF (by decide)

/-- The summand of `chartDivergence`. -/
noncomputable def term (F5 S5 : AmbientPoly 5) (j : Fin 5) (V : AmbientPoly 5) : AmbientPoly 5 :=
  NormalChart.normal F5 ^ 2 * S5 * pderiv j.succ V -
      NormalChart.normal F5 * S5 * pderiv j.succ F5 * pderiv (0 : Fin 6) V +
    (pderiv j.succ F5 * (S5 * pderiv (0 : Fin 6) (NormalChart.normal F5) +
        NormalChart.normal F5 * pderiv (0 : Fin 6) S5) -
      NormalChart.normal F5 * (S5 * pderiv j.succ (NormalChart.normal F5) +
        NormalChart.normal F5 * pderiv j.succ S5)) * V

lemma key_term (F5 S5 : AmbientPoly 5) (hF5 : IsWeightedHomogeneous wt F5 0)
    (hS5 : IsWeightedHomogeneous wt S5 0) (j : Fin 5) (V : AmbientPoly 5) :
    weightedHomogeneousComponent wt 1 (term F5 S5 j V) =
      term F5 S5 j (weightedHomogeneousComponent wt (numeratorCharacter j) V) := by
  have hw0 : wt 0 = 2 := rfl
  have hN5 : IsWeightedHomogeneous wt (NormalChart.normal F5) 4 :=
    wh_pderiv hF5 (by rw [hw0]; decide)
  have hA : IsWeightedHomogeneous wt (NormalChart.normal F5 ^ 2 * S5) 2 :=
    wh_mul (wh_pow hN5 rfl) hS5 (by decide)
  have hB : IsWeightedHomogeneous wt (NormalChart.normal F5 * S5 * pderiv j.succ F5)
      (4 - wt j.succ) :=
    wh_mul (wh_mul hN5 hS5 rfl) (wh_pderiv hF5 rfl)
      (by generalize wt j.succ = x; revert x; decide)
  have hC : IsWeightedHomogeneous wt
      (pderiv j.succ F5 * (S5 * pderiv (0 : Fin 6) (NormalChart.normal F5) +
          NormalChart.normal F5 * pderiv (0 : Fin 6) S5) -
        NormalChart.normal F5 * (S5 * pderiv j.succ (NormalChart.normal F5) +
          NormalChart.normal F5 * pderiv j.succ S5)) (2 - wt j.succ) := by
    refine wh_sub (wh_mul (wh_pderiv hF5 rfl) (wh_add (wh_mul hS5 (wh_pderiv hN5 rfl) rfl)
      (wh_mul hN5 (wh_pderiv hS5 rfl) ?_)) ?_)
      (wh_mul hN5 (wh_add (wh_mul hS5 (wh_pderiv hN5 rfl) rfl)
        (wh_mul hN5 (wh_pderiv hS5 rfl) ?_)) ?_)
    all_goals (try rw [hw0]); generalize wt j.succ = x; revert x; decide
  have e1 : (1 : ZMod 6) - 2 + wt j.succ = numeratorCharacter j := by
    show (1 : ZMod 6) - 2 + wt j.succ = 5 + wt j.succ
    generalize wt j.succ = x; revert x; decide
  have e2 : (1 : ZMod 6) - (4 - wt j.succ) + wt 0 = numeratorCharacter j := by
    show (1 : ZMod 6) - (4 - wt j.succ) + wt 0 = 5 + wt j.succ
    rw [hw0]; generalize wt j.succ = x; revert x; decide
  have e3 : (1 : ZMod 6) - (2 - wt j.succ) = numeratorCharacter j := by
    show (1 : ZMod 6) - (2 - wt j.succ) = 5 + wt j.succ
    generalize wt j.succ = x; revert x; decide
  unfold term
  rw [map_add, map_sub, comp_mul_left wt hA, comp_mul_left wt hB, comp_mul_left wt hC,
    comp_pderiv, comp_pderiv, e1, e2, e3]

lemma key (W : Fin 5 → AmbientPoly n) :
    weightedHomogeneousComponent wt 1 (divergenceCarrier denomX2Cubed W) =
      divergenceCarrier denomX2Cubed
        (fun j => weightedHomogeneousComponent wt (numeratorCharacter j) (W j)) := by
  show weightedHomogeneousComponent wt 1
      ((∑ j, term F denomX2Cubed j (W j)) + srcTerm denomX2Cubed) =
    (∑ j, term F denomX2Cubed j (weightedHomogeneousComponent wt (numeratorCharacter j) (W j))) +
      srcTerm denomX2Cubed
  rw [map_add, map_sum, (hSsrc _ hS).weightedHomogeneousComponent_same]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => key_term F denomX2Cubed hF hS j (W j))

lemma isCharacter_of_wh {χ : ZMod 6} {φ : AmbientPoly 5}
    (h : IsWeightedHomogeneous wt φ χ) : IsCharacter χ φ := by
  intro dd hd
  rw [← h hd]
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
  simp [wt, Nat.cast_sum, nsmul_eq_mul]

end P2M_f14712ee

open P2M_f14712ee in
theorem solution (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n)
    (hW : ∀ j, (W j).IsHomogeneous (3 + 7))
    (hQ : Q.IsHomogeneous (2 * 3 + 4))
    (heq : divergenceCarrier denomX2Cubed W = (F : AmbientPoly n) ^ 2 * Q) :
    ∃ (W' : Fin 5 → AmbientPoly n) (Q' : AmbientPoly n),
      (∀ j, (W' j).IsHomogeneous (3 + 7)) ∧
      Q'.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 1 (Q' : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W' j : AmbientPoly 5)) ∧
      divergenceCarrier denomX2Cubed W' = (F : AmbientPoly n) ^ 2 * Q' := by
  refine ⟨fun j => MvPolynomial.weightedHomogeneousComponent wt (numeratorCharacter j) (W j),
    MvPolynomial.weightedHomogeneousComponent wt 1 Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact comp_preserves wt _ 1 (hW j)
  · exact comp_preserves wt _ 1 hQ
  · exact isCharacter_of_wh (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  · intro j
    exact isCharacter_of_wh (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  · have h1 := congrArg (MvPolynomial.weightedHomogeneousComponent wt 1) heq
    rw [key W] at h1
    have h2 := comp_mul_left wt hF2 1 Q
    rw [sub_zero] at h2
    exact h1.trans h2
