-- Prove2me | Theorems.hex_3c.hex_16.Thm_GlobalTheory_GoodDepth_le_DF_of_mult_pos
-- name    : GlobalTheory.GoodDepth.le_DF_of_mult_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:18:46.076157+00:00
-- url     : https://prove2.me/theorems/3c164c7c-18bf-49b0-932e-6c8f9da21e46
-- title:
--   Good Depth: le DF of mult pos
-- statement:
--   The Good Depth construction uses the le DF of mult pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GoodPlaceDepthBoundProof.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GoodPlaceDepthBoundProof.lean#L23-L30

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthContentBoundProofStatement
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProofStatement
import Definitions.hex_6f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthContentBoundProofStatement
import Definitions.hex_17.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimePackagesDepthNonposStatement
import Definitions.hex_3e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ErealLeMulOfForallLe
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ForcedContentBoundsProgrammeValueGoodPrime
import Definitions.hex_41.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelLe
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_7d.hex_97.Def_Development_AutomorphicArithmetic_OrbitLabellings_PkgZeroCsNuNonposOfMonSupply
import Definitions.hex_d9.hex_7a.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowBoundLeFnumSumAddError
import Definitions.hex_9f.hex_03.Def_Development_AutomorphicArithmetic_OrbitLabellings_FMulLeastAdmissibleLevelRowsLe
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBoundStatement
import Definitions.hex_2b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GoodPlaceDepthBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
open GlobalTheory GlobalTheory.GoodDepth

theorem GlobalTheory.GoodDepth.le_DF_of_mult_pos {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    (Dw : Datum H) (a : (E →+* ℂ) × ℕ → ℕ) (τ : E →+* ℂ) (h : 0 < Dw.mult τ) : a (τ, 0) ≤ DF Dw a := by sorry
