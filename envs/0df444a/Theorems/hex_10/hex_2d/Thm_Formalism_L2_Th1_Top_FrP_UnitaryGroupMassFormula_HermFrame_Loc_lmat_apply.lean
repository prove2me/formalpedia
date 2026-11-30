-- Prove2me | Theorems.hex_10.hex_2d.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_lmat_apply
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc.lmat_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:12:28.142463+00:00
-- url     : https://prove2.me/theorems/102d795f-6f63-4af1-91ae-4f6a744a584b
-- title:
--   Loc: lmat apply
-- statement:
--   The Loc construction uses the lmat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/TransposeMulBlockDiagMul.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/TransposeMulBlockDiagMul.lean#L82-L84

import Definitions.hex_89.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_FrobStep
import Definitions.hex_ad.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_NormAddLeKur
import Definitions.hex_e4.hex_a6.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_TransposeMulBlockDiagMul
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
open Formalism.L2.Th1.Top.FrP
variable {l : ℕ} [Fact l.Prime] {m m' : Type}

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc.lmat_apply (δ : MaximalUnramifiedExtension l) (A B : Matrix m m' ℚ) (x : m) (y : m') :
    lmat δ A B x y = (A x y : MaximalUnramifiedExtension l) + δ * (B x y : MaximalUnramifiedExtension l) := by sorry
