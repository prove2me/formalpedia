-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FarRegularityLevels.abs_rhoC_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:47.076207+00:00
-- url     : https://prove2.me/submissions/ef6cc5c2-5bf9-487f-be29-12a34080d146

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FarRegOfLktUnitIneqFarNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FarRegularityLevels
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (rhoC rhoN lowK nsq vNormSq)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FarRegularityLevels
theorem _root_.solution (ε : Fin n → Bool) (a : Fin n) : |rhoC ε a| ≤ n := by
  unfold rhoC
  have h1 : ((univ.filter fun b => a < b ∧ ε b = ε a).card : ℝ) ≤ n := by
    have := card_filter_le (univ : Finset (Fin n)) (fun b => a < b ∧ ε b = ε a)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h2 : ((univ.filter fun b => b < a ∧ ε b = ε a).card : ℝ) ≤ n := by
    have := card_filter_le (univ : Finset (Fin n)) (fun b => b < a ∧ ε b = ε a)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h3 : (0 : ℝ) ≤ ((univ.filter fun b => a < b ∧ ε b = ε a).card : ℝ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ ((univ.filter fun b => b < a ∧ ε b = ε a).card : ℝ) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith
end GlobalTheory.CompanionTheory.FarRegularityLevels
