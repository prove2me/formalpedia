-- Prove2me | Theorems.hex_25.hex_87.Thm_GlobalTheory_ThLoc_GoodTwo_IsogenyReduction_sumInvPow_six
-- name    : GlobalTheory.ThLoc.GoodTwo.IsogenyReduction.sumInvPow_six
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:27:25.00981+00:00
-- url     : https://prove2.me/theorems/258735a9-e405-5afa-b52b-99d442d65b7b
-- title:
--   Isogeny Reduction: sum Inv Pow six
-- statement:
--   The Isogeny Reduction construction uses the sum Inv Pow six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsUnitConjugateNormTwoPowerTwoAdic.lean#L467-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsUnitConjugateNormTwoPowerTwoAdic.lean#L467-L477

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open GlobalTheory.ThLoc.GoodTwo.IsogenyReduction

theorem GlobalTheory.ThLoc.GoodTwo.IsogenyReduction.sumInvPow_six (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) :
    L.sumInvPow t 6 = (12 * L.derivWeierstrassP t ^ 2
      + 12 * L.weierstrassP t * (6 * L.weierstrassP t ^ 2 - L.g₂ / 2)) / 120 := by sorry
