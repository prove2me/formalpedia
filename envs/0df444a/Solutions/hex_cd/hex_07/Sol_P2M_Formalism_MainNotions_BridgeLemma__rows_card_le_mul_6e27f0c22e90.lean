-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_card_le_mul_6e27f0c22e90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:08:10.130727+00:00
-- url     : https://prove2.me/submissions/014a533d-50b8-4725-b4e9-b5bdeab50d99

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {α ι : Type} (Xs : Set α) (R : α → α → Prop) (hR : ∀ a ∈ Xs, R a a) (S : Finset ι) (f : ι → α)
    (hf : ∀ i ∈ S, f i ∈ Xs) (P : ℝ≥0∞)
    (hfib : ∀ i₀ ∈ S, ∀ S' : Finset ι, S' ⊆ S → (∀ i ∈ S', R (f i₀) (f i)) → ((S'.card : ℕ) : ℝ≥0∞) ≤ P) :
    ((S.card : ℕ) : ℝ≥0∞) ≤ ((cntCl Xs R : ℕ∞) : ℝ≥0∞) * P := by
  classical
  let cls : ι → Set α := fun i => {b | b ∈ Xs ∧ R (f i) b}
  have hfib' : ∀ O ∈ S.image cls, (((S.filter (fun i => cls i = O)).card : ℕ) : ℝ≥0∞) ≤ P := by
    intro O hO
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hO
    apply hfib i₀ hi₀ _ (Finset.filter_subset _ _)
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hmem : f i ∈ cls i := ⟨hf i hi'.1, hR _ (hf i hi'.1)⟩
    rw [hi'.2] at hmem
    exact hmem.2
  have hcl : (((S.image cls).card : ℕ) : ℕ∞) ≤ cntCl Xs R := by
    unfold cntCl
    rw [← Set.encard_coe_eq_coe_finsetCard]
    apply Set.encard_le_encard
    intro O hO
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hO)
    exact ⟨f i, hf i hi, rfl⟩
  have hcl' : (((S.image cls).card : ℕ) : ℝ≥0∞) ≤ ((cntCl Xs R : ℕ∞) : ℝ≥0∞) := by
    have h := ENat.toENNReal_le.mpr hcl
    rwa [ENat.toENNReal_coe] at h
  calc ((S.card : ℕ) : ℝ≥0∞)
      = ∑ O ∈ S.image cls, (((S.filter (fun i => cls i = O)).card : ℕ) : ℝ≥0∞) := by
        rw [Finset.card_eq_sum_card_image cls S, Nat.cast_sum]
    _ ≤ ∑ O ∈ S.image cls, P := Finset.sum_le_sum hfib'
    _ = (((S.image cls).card : ℕ) : ℝ≥0∞) * P := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((cntCl Xs R : ℕ∞) : ℝ≥0∞) * P := by gcongr
end Formalism.MainNotions.BridgeLemma₂
