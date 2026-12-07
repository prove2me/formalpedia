-- Prove2me | Theorems.hex_3f.hex_f7.Thm_GlobalTheory_Mem_SymChar_ResBar_symmetricOrderFrameModPlace_last_block
-- name    : GlobalTheory.Mem.SymChar.ResBar.symmetricOrderFrameModPlace_last_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:47:24.484486+00:00
-- url     : https://prove2.me/theorems/3ff747a3-429a-53eb-b812-acfcc66d1402
-- title:
--   Res Bar: symmetric Order Frame Mod Place last block
-- statement:
--   The Res Bar construction uses the symmetric Order Frame Mod Place last block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricCharResidueConjEqWeightedUnipotentSum.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricCharResidueConjEqWeightedUnipotentSum.lean#L102-L110

import Mathlib
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_3b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMatrixModPlaceInFamilyInvStatement
import Definitions.hex_27.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjIdempotentSubOneMemPlaceIdealStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianE0SymmetricFrameStatement
import Definitions.hex_8c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianZ0SymmetricFrameStatement
import Definitions.hex_df.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormMiddleSymmetricFrameNotOneAtStatement
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymEdgeConjWeightedSumEqFlagAndUnipotentPairsStatement
import Definitions.hex_99.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricCharResidueConjEqWeightedUnipotentSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymChar GlobalTheory.Mem.SymChar.ResBar
variable {D : D7}

theorem GlobalTheory.Mem.SymChar.ResBar.symmetricOrderFrameModPlace_last_block (X : HidaSetting D) (w : HeightOneSpectrum (𝓞 D.host.E)) (a : Fin D.R.rS) (p : Fin D.R.r)
    (hp : p.val = 2 * D.R.rS + D.R.k - a.val) : GlobalTheory.Mem.SymFrame.symVec X w p = X.f0 a := by sorry
