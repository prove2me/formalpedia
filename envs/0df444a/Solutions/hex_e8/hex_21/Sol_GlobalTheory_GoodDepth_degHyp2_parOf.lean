-- Prove2me | solution 1 for GlobalTheory.GoodDepth.degHyp2_parOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:25:19.118812+00:00
-- url     : https://prove2.me/submissions/b81e3af5-7394-4c9f-b48e-a9573945cf21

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
namespace GlobalTheory.GoodDepth
theorem _root_.solution {N : NumDatum} {j : ℕ} {W : RPl N.R → ℕ} {T θ0 rest C1 : ℝ}
    (h : RF.DegHyp2 (parAt N j 1 fun z _ => z) W T θ0 rest C1) (l : ℕ) : RF.DegHyp2 (parOf N j l) W T θ0 rest C1 :=
  ⟨h.T_one, h.w_pos, h.TW_lo, h.TW_hi, h.th_rng, h.th_m, h.rest_nonneg, h.rest_le⟩
end GlobalTheory.GoodDepth
