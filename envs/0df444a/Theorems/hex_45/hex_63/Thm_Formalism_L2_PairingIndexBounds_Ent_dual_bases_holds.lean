-- Prove2me | Theorems.hex_45.hex_63.Thm_Formalism_L2_PairingIndexBounds_Ent_dual_bases_holds
-- name    : Formalism.L2.PairingIndexBounds.Ent.dual_bases_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:23:25.213152+00:00
-- url     : https://prove2.me/theorems/456359b1-909d-5b06-bc4f-5cc3e02ea0eb
-- title:
--   Ent: dual bases holds
-- statement:
--   The Ent construction uses the dual bases holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/PolyKTorsionFree.lean#L44-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/PolyKTorsionFree.lean#L44-L124

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_ba.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_PolyKTorsionFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Model

theorem Formalism.L2.PairingIndexBounds.Ent.dual_bases_holds : DualBases := by sorry
