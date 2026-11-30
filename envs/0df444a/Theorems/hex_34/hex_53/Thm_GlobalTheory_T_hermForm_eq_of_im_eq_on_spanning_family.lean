-- Prove2me | Theorems.hex_34.hex_53.Thm_GlobalTheory_T_hermForm_eq_of_im_eq_on_spanning_family
-- name    : GlobalTheory.T.hermForm_eq_of_im_eq_on_spanning_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:30:20.948913+00:00
-- url     : https://prove2.me/theorems/3453d4ee-e182-4a66-b5ef-56e5b0ceb6f4
-- title:
--   T: herm Form eq of im eq on spanning family
-- statement:
--   The T construction uses the herm Form eq of im eq on spanning family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermFormEqOfImEqOnSpanningLatticeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermFormEqOfImEqOnSpanningLatticeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_94.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImEqOnSpanningLattice
import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_2a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImEqOnSpanningLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermForm_eq_of_im_eq_on_spanning_family : ∀ {g : ℕ} {L : Type} [AddCommGroup L] (P : L →+ (Fin g → ℂ)), Submodule.span ℝ (Set.range P) = ⊤ → ∀ (Hm : Matrix (Fin g) (Fin g) ℂ) (h h' : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)), (∀ a b, (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (h (P a)) (h (P b))).im = (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (h' (P a)) (h' (P b))).im) → ∀ x y, ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (h x) (h y) = ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (h' x) (h' y) := by sorry
