-- Prove2me | Theorems.hex_0c.hex_cf.Thm_MainStatements_WeightKernel_Dec_DDerMemc_lineSm
-- name    : MainStatements.WeightKernel.Dec.DDerMemc.lineSm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:43:45.343984+00:00
-- url     : https://prove2.me/theorems/0ccf5dd2-8d0b-5977-89cf-ac02c536fae0
-- title:
--   DDer Memc: line Sm
-- statement:
--   The DDer Memc construction uses the line Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/DDerMemc.lean#L26-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/DDerMemc.lean#L26-L50

import Definitions.hex_2d.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_Variation
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_e1.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodFunctionLineDerivative
import Definitions.hex_15.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_DDerMemc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain Matrix
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.RapidDecay GlobalTheory.CompanionTheory.RegInt
open scoped ContDiff ComplexConjugate Topology
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.Dec MainStatements.WeightKernel.Dec.DDerMemc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem MainStatements.WeightKernel.Dec.DDerMemc.lineSm (h : IsCMExt F E σ) {b : ℝ → GAd σ J} (hb : IsRealLine σ J b) :
    ContDiff ℝ ∞ fun t => infCoord σ J (projInf σ J (b t)) := by sorry
