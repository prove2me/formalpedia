-- Prove2me | Theorems.hex_16.hex_a1.Thm_GlobalTheory_AlcZero_isGLSubmodule_of_stable
-- name    : GlobalTheory.AlcZero.isGLSubmodule_of_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:53:26.543561+00:00
-- url     : https://prove2.me/theorems/16a1fe6f-f154-5857-9e98-e590e1b5c966
-- title:
--   Alc Zero: is GLSubmodule of stable
-- statement:
--   The Alc Zero construction uses the is GLSubmodule of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DualWeylModuleSimpleCharZero.lean#L73-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DualWeylModuleSimpleCharZero.lean#L73-L123

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_f7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceRowOperatorPowerDualWeylFieldSmul
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqWeightsOfTraceEPowerHighestWeightValueEq
import Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsRowOperatorStableDualWeylAndGLSubmodules
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HighestWeightVectorMemOfLtStableDualWeyl
import Definitions.hex_65.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowDegDominatedOfMemDualWeylModuleStatement
import Definitions.hex_5f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceGlMatrixUnitPowHighestWeightModStatement
import Definitions.hex_6a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualWeylHighestWeightSpaceLineFieldStatement
import Definitions.hex_0d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDominantHighestVectorOfLtStableStatement
import Definitions.hex_d1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsRelationsDivPowBaseChangStatement
import Definitions.hex_71.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsActionOnRowWeightStatement
import Definitions.hex_2c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceRowOperatorPowerDualWeylFieldSmulStatement
import Definitions.hex_03.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanMapOfEvalMemOfNeZeroStatement
import Definitions.hex_66.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualWeylModuleSimpleCharZero
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.AlcZero

theorem GlobalTheory.AlcZero.isGLSubmodule_of_stable (k : Type) [Field k] [Infinite k] (N : ℕ) (lam : DomWeight N)
    (M : Submodule k (MvPolynomial (Fin N × Fin N) k))
    (hG : ∀ g : GL (Fin N) k, ∀ f ∈ M, sqAct k N lam g f ∈ M) : GlobalTheory.Published.IsGLSubmodule k N lam M := by sorry
