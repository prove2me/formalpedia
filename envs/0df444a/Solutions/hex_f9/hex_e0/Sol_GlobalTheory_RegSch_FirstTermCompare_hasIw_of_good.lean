-- Prove2me | solution 1 for GlobalTheory.RegSch.FirstTermCompare.hasIw_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:29.08373+00:00
-- url     : https://prove2.me/submissions/a6f42e8c-8452-4320-ba6a-4de048bbe501

import Mathlib
import Definitions.hex_a1.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__FirstTermIdentitySchrodinger_d294fa2642a8bb3e
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_FirstTermIdentity
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_b6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilizeStatement
import Definitions.hex_9b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GoodMajorantLevelConjUnitaryAdelicMaximalCompactStatement
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactAverageSchwartzProjectionMemAdelicSchwartStatement
import Definitions.hex_84.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaPartialFourierIntegralMemAdelicSchwartzStatement
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_75.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSchwartzVectorField
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstTermExistenceOfUniversal
import Theorems.hex_d6.hex_12.Thm_GlobalTheory_Core_Rk_IP_Model_isSplit_two
import Theorems.hex_f4.hex_f7.Thm_GlobalTheory_T_adelic_iwasawa_decomposition_wittIsotropicStabilizer
import Theorems.hex_d8.hex_00.Thm_GlobalTheory_T_goodMajorantLevel_conj_unitaryAdelicMaximalCompact
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.FirstTermCompare
variable {D : D7}
namespace GlobalTheory.RegSch.FirstTermCompare
theorem _root_.solution {T T₀ : HSp D} {r : ℕ} (d : HypDec T T₀ r) {l : Lvl T} (hl : l.Good) :
    HasIw d l.K ∧ IsCompact (l.K : Set (GA D T)) := by
  have h := GlobalTheory.T.goodMajorantLevel_conj_unitaryAdelicMaximalCompact D T T₀ r d l.c hl.2.2
    (GlobalTheory.T.adelic_iwasawa_decomposition_wittIsotropicStabilizer D T T₀ r d l.c GlobalTheory.Core.Rk.IP.Model.isSplit_two hl.2.2) l hl
  exact ⟨h.1, h.2.1⟩
end GlobalTheory.RegSch.FirstTermCompare
