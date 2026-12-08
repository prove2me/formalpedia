-- Prove2me | Theorems.hex_09.hex_83.Thm_GlobalTheory_FinPtsGen_Cong_mul_mem_latHat
-- name    : GlobalTheory.FinPtsGen.Cong.mul_mem_latHat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:43:51.229824+00:00
-- url     : https://prove2.me/theorems/0983c2e9-684a-5e46-af78-1ff1e3f84117
-- title:
--   Cong: mul mem lat Hat
-- statement:
--   The Cong construction uses the mul mem lat Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryPointsMemOfLevelAndSplitPlace.lean#L78-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryPointsMemOfLevelAndSplitPlace.lean#L78-L112

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
import Theorems.hex_5b.hex_a0.Thm_GlobalTheory_Ker_DCos_mul_mem_latHat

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

theorem GlobalTheory.FinPtsGen.Cong.mul_mem_latHat {D : D7} {n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) :
    ∀ a ∈ intAE D, ∀ y ∈ Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (Λ : Set (Fin n → D.host.E)),
      (fun i => a * y i) ∈ Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (Λ : Set (Fin n → D.host.E)) := by sorry
