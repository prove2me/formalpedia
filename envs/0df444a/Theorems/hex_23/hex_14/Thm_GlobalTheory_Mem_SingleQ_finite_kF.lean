-- Prove2me | Theorems.hex_23.hex_14.Thm_GlobalTheory_Mem_SingleQ_finite_kF
-- name    : GlobalTheory.Mem.SingleQ.finite_kF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:28:31.580187+00:00
-- url     : https://prove2.me/theorems/231422f8-7715-54b4-bf07-9a80bbc96058
-- title:
--   Single Q: finite k F
-- statement:
--   The Single Q construction uses the finite k F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SingleBlockDoublingIntegralValue.lean#L321-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SingleBlockDoublingIntegralValue.lean#L321-L321

import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_e6.hex_a6.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsClosedLowUni
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalAtCompletionIntegersChosenUniformiserStatement
import Definitions.hex_33.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardResidueRingCompletionChosenUniformiserStatement
import Definitions.hex_dc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHaarGLCompletionIntegersVolOneStatement
import Definitions.hex_8c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOneStatement
import Definitions.hex_7f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardGLFiniteFieldEqPowMulProdStatement
import Definitions.hex_41.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SingleBlockDoublingIntegralValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SingleQ
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))

theorem GlobalTheory.Mem.SingleQ.finite_kF : Finite (kF (OP P) ((piP P : (P.adicCompletion L)ˣ) : P.adicCompletion L) (piP_mem P)) := by sorry
