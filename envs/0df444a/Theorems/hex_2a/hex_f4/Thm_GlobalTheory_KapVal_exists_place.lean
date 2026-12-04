-- Prove2me | Theorems.hex_2a.hex_f4.Thm_GlobalTheory_KapVal_exists_place
-- name    : GlobalTheory.KapVal.exists_place
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:33.496893+00:00
-- url     : https://prove2.me/theorems/2af452e2-f57b-5f02-a579-11521464f502
-- title:
--   Kap Val: exists place
-- statement:
--   The Kap Val construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormKappaSqMulDetIsometryEqOne.lean#L44-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormKappaSqMulDetIsometryEqOne.lean#L44-L79

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_cc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelativeDeterminantIsometryNormOneStatement
import Definitions.hex_06.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticAtMostTwoPrimesOverStatement
import Definitions.hex_4e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugateEmbeddingsInduceDifferentPrimesSplitStatement
import Definitions.hex_67.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationOfGeneratorOfPowStatement
import Definitions.hex_48.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ComplexPadicNormKappaSplitPrimeStatement
import Definitions.hex_f3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormKappaSqMulDetIsometryEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.KapVal
open IsDedekindDomain
variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.KapVal.exists_place (j : K →+* ℂ_[q]) :
    ∃ w : HeightOneSpectrum (𝓞 K), ((q : ℕ) : 𝓞 K) ∈ w.asIdeal ∧ ∀ y : 𝓞 K, y ∈ w.asIdeal ↔ ‖j (y : K)‖ < 1 := by sorry
