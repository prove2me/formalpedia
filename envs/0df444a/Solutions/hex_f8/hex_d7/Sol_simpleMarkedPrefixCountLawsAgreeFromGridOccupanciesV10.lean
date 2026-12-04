-- Prove2me | solution 1 for simpleMarkedPrefixCountLawsAgreeFromGridOccupanciesV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:39:42.769827+00:00
-- url     : https://prove2.me/submissions/f4ec5c20-9947-4b8a-b402-7ee321e00f52

import Theorems.hex_70.hex_64.Thm_simpleWindowPrefixCountFromEqualCellsV10
import Theorems.hex_a7.hex_74.Thm_commonLawsTransferThroughEventuallyExactMeshesV9
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' E J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [Finite J]
    (P : Measure Ω) (P' : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure P']
    (X : Ω → Measure (NNReal × E)) (Y : Ω' → Measure (NNReal × E))
    (hX : Measurable X) (hY : Measurable Y)
    (H : NNReal) (t : J → NNReal) (ht : ∀ j, t j ≤ H)
    (B : J → Set E) (hB : ∀ j, MeasurableSet (B j))
    (hSX : ∀ᵐ w ∂P, ∀ j, ∃ A : Set (NNReal × E), Set.InjOn Prod.fst A ∧
      (A ∩ (Ioc 0 H ×ˢ B j)).Finite ∧ X w = Measure.sum (fun a : A => Measure.dirac a.val))
    (hSY : ∀ᵐ w ∂P', ∀ j, ∃ A : Set (NNReal × E), Set.InjOn Prod.fst A ∧
      (A ∩ (Ioc 0 H ×ˢ B j)).Finite ∧ Y w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    let d (n : Nat) := H / ((n:NNReal)+1)
    let cell (n : Nat) (i : Fin (n+1)) :=
      Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n)
    (∀ n, Measure.map (fun w (a : Fin (n+1) × J) => decide (X w (cell n a.1 ×ˢ B a.2) ≠ 0)) P =
      Measure.map (fun w (a : Fin (n+1) × J) => decide (Y w (cell n a.1 ×ˢ B a.2) ≠ 0)) P') →
    Measure.map (fun w j => X w (Ioc 0 (t j) ×ˢ B j)) P =
      Measure.map (fun w j => Y w (Ioc 0 (t j) ×ˢ B j)) P' := by
  classical
  let d (n : Nat) := H / ((n:NNReal)+1)
  let cell (n : Nat) (i : Fin (n+1)) :=
    Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n)
  let occ {W : Type} (F : W → Measure (NNReal × E)) (n : Nat) (w : W) (a : Fin (n+1) × J) :=
    decide (F w (cell n a.1 ×ˢ B a.2) ≠ 0)
  let decode (n : Nat) (z : Fin (n+1) × J → Bool) (j : J) : ENNReal :=
    ∑ i : Fin (n+1), if (i.val:NNReal)*d n < t j ∧ z (i,j) = true then 1 else 0
  dsimp only
  intro hg
  have ho {W : Type} [MeasurableSpace W] (F : W → Measure (NNReal × E)) (hF : Measurable F)
      (n : Nat) : Measurable (occ F n) := by
    apply measurable_pi_lambda _ (fun a => ?_)
    have hm : MeasurableSet {w | F w (cell n a.1 ×ˢ B a.2) = 0} :=
      measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_Ioc.prod (hB a.2))).comp hF) measurable_const
    apply measurable_to_countable'
    intro b
    cases b
    · have he : (fun w => occ F n w a) ⁻¹' {false} = {w | F w (cell n a.1 ×ˢ B a.2) = 0} := by
        ext w
        simp [occ]
      rw [he]
      exact hm
    · have he : (fun w => occ F n w a) ⁻¹' {true} = {w | F w (cell n a.1 ×ˢ B a.2) = 0}ᶜ := by
        ext w
        simp [occ]
      rw [he]
      exact hm.compl
  have hd (n : Nat) : Measurable (decode n) := by
    apply measurable_pi_lambda _ (fun j => ?_)
    apply Finset.measurable_sum
    intro i _
    apply Measurable.ite _ measurable_const measurable_const
    by_cases hh : (i.val:NNReal)*d n < t j
    · simp only [hh,true_and]
      apply measurableSet_eq_fun (measurable_pi_apply (i,j)) measurable_const
    · simp [hh]
  have he {W : Type} [MeasurableSpace W] (F : W → Measure (NNReal × E)) (hF : Measurable F) :
      Measurable (fun w j => F w (Ioc 0 (t j) ×ˢ B j)) :=
    measurable_pi_lambda _ (fun j => (Measure.measurable_coe (measurableSet_Ioc.prod (hB j))).comp hF)
  have lim {W : Type} [MeasurableSpace W] (Q : Measure W)
      (F : W → Measure (NNReal × E))
      (hs : ∀ᵐ w ∂Q, ∀ j, ∃ A : Set (NNReal × E), Set.InjOn Prod.fst A ∧
        (A ∩ (Ioc 0 H ×ˢ B j)).Finite ∧ F w = Measure.sum (fun a : A => Measure.dirac a.val)) :
      ∀ᵐ w ∂Q, ∀ᶠ n in atTop, decode n (occ F n w) = (fun j => F w (Ioc 0 (t j) ×ˢ B j)) := by
    filter_upwards [hs] with w hw
    have h (j : J) : ∀ᶠ n in atTop, decode n (occ F n w) j = F w (Ioc 0 (t j) ×ˢ B j) := by
      obtain ⟨A,hA,hfin,hF⟩ := hw j
      simpa only [decode,occ,decide_eq_true_eq,hF,d,cell] using
        simpleWindowPrefixCountFromEqualCellsV10 A hA (B j) (hB j) H hfin (t j) (ht j)
    filter_upwards [Filter.eventually_all.mpr h] with n hn
    exact funext hn
  refine commonLawsTransferThroughEventuallyExactMeshesV9 P P' _ _ (he X hX) (he Y hY)
    (fun n => decode n ∘ occ X n) (fun n => decode n ∘ occ Y n)
    (fun n => (hd n).comp (ho X hX n)) (fun n => (hd n).comp (ho Y hY n))
    (lim P X hSX) (lim P' Y hSY) ?_
  intro n
  rw [← Measure.map_map (hd n) (ho X hX n),← Measure.map_map (hd n) (ho Y hY n)]
  exact congrArg (Measure.map (decode n)) (hg n)
