-- Prove2me | solution 1 for GlobalTheory.T.exists_affine_period_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:38.698968+00:00
-- url     : https://prove2.me/submissions/5ca3867c-a8db-4f0a-a58a-d1338234a139

import Mathlib
import Definitions.hex_cb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinate
import Mathlib
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_20.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinateStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_ec.Thm_GlobalTheory_FrameLastRow_lastRow_moves


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (τ₁ : E →+* ℂ), τ₁ ∈ X.Ψ → ∀ (i : ℕ), X.p0 + i + 1 = r → ∃ κ : Frame X.Ψ r → Fin r → ℂ, ContinuousOn κ X.dom ∧ (∀ O : Set (Frame X.Ψ r), IsOpen O → O ⊆ X.dom → ∀ x ∈ O, ∀ ξ : Fin r → ℂ, ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, ∃ x' ∈ O, κ x' = κ x + t • ξ) ∧ ∀ x ∈ X.dom, ∀ v, Formalism.L2.PjFree.perFr X x v τ₁ i = κ x ⬝ᵥ Data.emb τ₁ v := by
  first | exact @GlobalTheory.FrameLastRow.lastRow_moves | exact GlobalTheory.FrameLastRow.lastRow_moves | (intros; apply GlobalTheory.FrameLastRow.lastRow_moves <;> assumption)
end _root_.GlobalTheory.T
