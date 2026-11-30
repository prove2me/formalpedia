-- Prove2me | Theorems.hex_38.hex_b0.Thm_P2M_PositivityTheory_Rg_Cz_J_regFun_cmul__37ee38758c41
-- name    : P2M_PositivityTheory_Rg_Cz_J_regFun_cmul__37ee38758c41
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:37.60487+00:00
-- url     : https://prove2.me/theorems/38b0f04f-705b-594b-8759-a89ae659ba43
-- title:
--   P2 M Positivity Theory Rg Cz J reg Fun cmul  37ee38758c41: P2 M Positivity Theory Rg Cz J reg Fun cmul  37ee38758c41
-- statement:
--   The P2 M Positivity Theory Rg Cz J reg Fun cmul  37ee38758c41 construction uses the P2 M Positivity Theory Rg Cz J reg Fun cmul  37ee38758c41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L42-L43

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a5.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_ProductIdentities
import Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem P2M_PositivityTheory_Rg_Cz_J_regFun_cmul__37ee38758c41 (c : ℂ) {f : GL (Fin a) (Cinf E) → ℂ} (hf : f ∈ regFun E a) :
    (fun y => c * f y) ∈ regFun E a := by sorry

alias «PositivityTheory».«Rg».«Cz».«J».«regFun_cmul'» := P2M_PositivityTheory_Rg_Cz_J_regFun_cmul__37ee38758c41
