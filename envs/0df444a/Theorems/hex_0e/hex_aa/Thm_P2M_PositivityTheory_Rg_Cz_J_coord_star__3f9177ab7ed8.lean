-- Prove2me | Theorems.hex_0e.hex_aa.Thm_P2M_PositivityTheory_Rg_Cz_J_coord_star__3f9177ab7ed8
-- name    : P2M_PositivityTheory_Rg_Cz_J_coord_star__3f9177ab7ed8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:36:55.24974+00:00
-- url     : https://prove2.me/theorems/0eaaa199-b010-5dfa-8102-a3d2021370ef
-- title:
--   P2 M Positivity Theory Rg Cz J coord star  3f9177ab7ed8: P2 M Positivity Theory Rg Cz J coord star  3f9177ab7ed8
-- statement:
--   The P2 M Positivity Theory Rg Cz J coord star  3f9177ab7ed8 construction uses the P2 M Positivity Theory Rg Cz J coord star  3f9177ab7ed8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L26-L27

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a5.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_ProductIdentities
import Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem P2M_PositivityTheory_Rg_Cz_J_coord_star__3f9177ab7ed8 (τ : E →+* ℂ) (x : Cinf E) : coord τ (star x) = starRingEnd ℂ (coord τ x) := by sorry

alias «PositivityTheory».«Rg».«Cz».«J».«coord_star'» := P2M_PositivityTheory_Rg_Cz_J_coord_star__3f9177ab7ed8
