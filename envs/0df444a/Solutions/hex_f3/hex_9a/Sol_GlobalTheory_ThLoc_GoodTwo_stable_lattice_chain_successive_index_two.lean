-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.stable_lattice_chain_successive_index_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:28:51.606313+00:00
-- url     : https://prove2.me/submissions/59790e89-9c4e-4f27-80e2-8eebc2c5a27f

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_f0.hex_df.Thm_PI_GoodTwo_ChainBetweenPairs_chain_core
import Theorems.hex_d5.hex_fe.Thm_PI_GoodTwo_ChainBetweenPairs_conj_omega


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
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution : Chain := by
  intro d L hd hL h x y hy hN π hπ
  rcases hπ with hπ | hπ
  · exact ChainBetweenPairs.chain_core d L hd hL h x y hy hN π hπ
  · refine ChainBetweenPairs.chain_core d L hd hL h (x + y) (-y) hy.neg (by rw [← hN]; ring) π ?_
    rw [hπ, ChainBetweenPairs.conj_omega]
    push_cast
    ring
end GlobalTheory.ThLoc.GoodTwo
