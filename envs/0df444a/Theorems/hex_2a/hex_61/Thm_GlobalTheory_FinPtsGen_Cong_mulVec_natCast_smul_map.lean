-- Prove2me | Theorems.hex_2a.hex_61.Thm_GlobalTheory_FinPtsGen_Cong_mulVec_natCast_smul_map
-- name    : GlobalTheory.FinPtsGen.Cong.mulVec_natCast_smul_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:42:20.173344+00:00
-- url     : https://prove2.me/theorems/2a615be6-9918-5e1e-bc6d-1f0ec4e1d831
-- title:
--   Cong: mul Vec nat Cast smul map
-- statement:
--   The Cong construction uses the mul Vec nat Cast smul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryPointsMemOfLevelAndSplitPlace.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryPointsMemOfLevelAndSplitPlace.lean#L143-L149

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.FinPtsGen GlobalTheory.FinPtsGen.Cong

theorem GlobalTheory.FinPtsGen.Cong.mulVec_natCast_smul_map {D : D7} {n : ℕ} (P : Matrix (Fin n) (Fin n) D.host.E) (d : ℕ)
    (z : Fin n → Af D.host.F ⊗[D.host.F] D.host.E) :
    ((d : D.host.E) • P).map (inclR (F := D.host.F) (Af D.host.F)) *ᵥ z =
      fun i => (d : Af D.host.F ⊗[D.host.F] D.host.E) * (P.map (inclR (F := D.host.F) (Af D.host.F)) *ᵥ z) i := by sorry
