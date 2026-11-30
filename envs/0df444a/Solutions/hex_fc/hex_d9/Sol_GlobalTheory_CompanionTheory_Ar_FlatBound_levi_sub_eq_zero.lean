-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlatBound.levi_sub_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:22.080487+00:00
-- url     : https://prove2.me/submissions/12b14ae1-6a4c-44be-840c-42b265ba3a1e

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_56.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBoth
import Theorems.hex_07.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_levi_potT_eq_zero
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlatBound
variable {e : ℕ} {σ : Type} (S : PB.AnSys e σ) (a : σ)
namespace GlobalTheory.CompanionTheory.Ar.FlatBound
theorem _root_.solution (h : ∀ t, IsPsh S.A ((S.potT a t).rsmul (-1)) ∧ IsPsh S.A (S.potT a t))
    {t t' : ℝ} (ht : 0 < t) (ht₀ : t ≤ S.t₀) (ht' : 0 < t') (ht₀' : t' ≤ S.t₀) (j : Fin S.A.n)
    {y : Fin e → ℂ} (hy : y ∈ (S.A.chart j).target) (w : Fin e → ℂ) :
    levi ((fun x => S.phT a t x - S.phT a t' x) ∘ (S.A.chart j).symm) y w = 0 := by
  obtain ⟨hG, h1⟩ := levi_potT_eq_zero S a h ht ht₀ j hy w
  obtain ⟨hG', h2⟩ := levi_potT_eq_zero S a h ht' ht₀' j hy w
  have heq : (fun x => S.phT a t x - S.phT a t' x) ∘ (S.A.chart j).symm =
      fun z => ((S.potT a t).φ ((S.A.chart j).symm y) ∘ (S.A.chart j).symm) z +
        (-1) * ((S.potT a t').φ ((S.A.chart j).symm y) ∘ (S.A.chart j).symm) z := by
    funext z
    have e1 : ∀ s, (S.potT a s).φ ((S.A.chart j).symm y) ((S.A.chart j).symm z) =
        (S.th a).φ ((S.A.chart j).symm y) ((S.A.chart j).symm z) +
          S.phT a s ((S.A.chart j).symm z) := fun _ => rfl
    simp only [Function.comp_apply, e1]
    ring
  rw [heq, levi_add_smul (-1) hG hG' w, h1, h2]
  ring
end GlobalTheory.CompanionTheory.Ar.FlatBound
