-- Prove2me | Theorems.hex_18.hex_12.Thm_GlobalTheory_Fam_ChiZero_stepZeroColumnLevelType_eq_of_congruent_typePrimes
-- name    : GlobalTheory.Fam.ChiZero.stepZeroColumnLevelType_eq_of_congruent_typePrimes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:13:45.821259+00:00
-- url     : https://prove2.me/theorems/18120298-5296-54ba-bb4c-acdcbad471fc
-- title:
--   Chi Zero: step Zero Column Level Type eq of congruent type Primes
-- statement:
--   The Chi Zero construction uses the step Zero Column Level Type eq of congruent type Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StepZeroChartCharacterEqMemberChartCharacterStdB.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StepZeroChartCharacterEqMemberChartCharacterStdB.lean#L116-L128

import Mathlib
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartsReadingStepZero
import Definitions.hex_89.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElementSameCharacterNearBad
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
import Definitions.hex_25.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfMem
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepZeroChartCharacterEqMemberChartCharacterStdB
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.ChiZero
open GlobalTheory.Mem.Col2.MemChart
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X)

theorem GlobalTheory.Fam.ChiZero.stepZeroColumnLevelType_eq_of_congruent_typePrimes (u : B.Word) (x x' : levelZeroSubgroupOfWord I u)
    (h : ∀ w ∈ (B.primes X).vGs, ∃ D, 1 ≤ D ∧ GlobalTheory.TwU.CongAt (F := B.host.F) (E := B.host.E) w D (x.1⁻¹ * x'.1)) :
    typ0 I u x = typ0 I u x' := by sorry
