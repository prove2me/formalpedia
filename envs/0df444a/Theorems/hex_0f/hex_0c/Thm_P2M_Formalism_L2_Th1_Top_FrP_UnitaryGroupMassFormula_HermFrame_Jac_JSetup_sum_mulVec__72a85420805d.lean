-- Prove2me | Theorems.hex_0f.hex_0c.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_sum_mulVec__72a85420805d
-- name    : P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_sum_mulVec__72a85420805d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:39:53.763796+00:00
-- url     : https://prove2.me/theorems/0f0c3f2f-ca86-42f7-99e3-169c59733c0c
-- title:
--   P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup sum mul Vec  72a85420805d: P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup sum mul Vec
-- statement:
--   The P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup sum mul Vec  72a85420805d construction uses the P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup sum mul Vec  72a85420805d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/InsSuccAbove.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/InsSuccAbove.lean#L12-L17

import Definitions.hex_4b.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_HfSelfProj
import Definitions.hex_39.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_InsSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac
open Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
variable {K : Type*} [Field K] (S : JSetup K)

theorem P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_sum_mulVec__72a85420805d {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : κ → Matrix ι ι K) (x : ι → K) :
    (∑ c ∈ s, A c) *ᵥ x = ∑ c ∈ s, A c *ᵥ x := by sorry

alias «Formalism».«L2».«Th1».«Top».«FrP».«UnitaryGroupMassFormula».«HermFrame».«Jac».«JSetup».«sum_mulVec'» := P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_sum_mulVec__72a85420805d
