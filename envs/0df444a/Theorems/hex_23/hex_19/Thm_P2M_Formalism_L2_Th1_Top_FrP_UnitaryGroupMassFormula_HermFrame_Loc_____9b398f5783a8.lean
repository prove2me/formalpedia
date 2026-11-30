-- Prove2me | Theorems.hex_23.hex_19.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_____9b398f5783a8
-- name    : P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_____9b398f5783a8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:39:03.9078+00:00
-- url     : https://prove2.me/theorems/2319c23b-1b81-5197-bd1d-faf69c215763
-- title:
--   P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Loc     9b398f5783a8: P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Loc     9b398f5783a8
-- statement:
--   The P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Loc     9b398f5783a8 construction uses the P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Loc     9b398f5783a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/LocPad.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/LocPad.lean#L66-L67

import Definitions.hex_58.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_IsUnitaryK
import Definitions.hex_f2.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocPad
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
open Formalism.L2.Th1.Top.FrP
variable (l : ℕ) [Fact l.Prime]

theorem P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_____9b398f5783a8 (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (x : ℤ_[l]) : σ (ψ l x) = ψ l x := by sorry

alias «Formalism».«L2».«Th1».«Top».«FrP».«UnitaryGroupMassFormula».«HermFrame».«Loc».«σ_ψ» := P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_____9b398f5783a8
