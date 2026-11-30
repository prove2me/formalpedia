-- Prove2me | Theorems.hex_11.hex_27.Thm_GlobalTheory_CompanionTheory_CapelliMap_map_etr
-- name    : GlobalTheory.CompanionTheory.CapelliMap.map_etr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:53:55.976784+00:00
-- url     : https://prove2.me/theorems/11276a05-a620-55c0-bde5-7a8be615bdd5
-- title:
--   Capelli Map: map etr
-- statement:
--   The Capelli Map construction uses the map etr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapQdetEtr.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapQdetEtr.lean#L39-L43

import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_bd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapQdetEtr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapelliMap
variable {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

theorem GlobalTheory.CompanionTheory.CapelliMap.map_etr (φ : A →ₐ[ℂ] B) {n : ℕ} (X : Fin n → Fin n → A) (k : ℕ) :
    φ (Formalism.REAL.etr X k) = Formalism.REAL.etr (fun a b => φ (X a b)) k := by sorry
