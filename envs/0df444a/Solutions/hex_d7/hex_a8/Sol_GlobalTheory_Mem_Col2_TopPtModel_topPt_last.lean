-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TopPtModel.topPt_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:39:13.72802+00:00
-- url     : https://prove2.me/submissions/551e9b28-277b-46c7-aee9-be1f825a61c6

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_40.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointOverXHasAdelicPointBlockExtendMul
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_cf.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicTwistDiagonalAtPrimes
import Definitions.hex_f2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimesAwayLevelAndTypePrimes
import Definitions.hex_fd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPtOfMulK1Standard
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotTopPtOne
import Theorems.hex_6d.hex_32.Thm_GlobalTheory_Mem_Col2_TopPtModel_topPt_base
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_9b.hex_aa.Thm_GlobalTheory_Mem_Col2_TwistPrimes_twist_primes_away
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TilX Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TopPtModel
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
namespace GlobalTheory.Mem.Col2.TopPtModel
theorem _root_.solution (hI : I.Ok) {u : B.Word} {a : I.ι} {k : GA B (B.R.N B.R.m)} [NeZero (B.R.N B.R.m - 1)] (h : I.TopPt l Z u a k)
    (P : I.Q a) (i : Fin (B.R.N B.R.m)) : adAt B.host.F P.1 (k.1 i (Br.iL (N_m_succ B.R))) =
      algebraMap B.host.E _ ((Pi.single (Br.iL (N_m_succ B.R)) ((X.piT u : 𝓞 B.host.E) : B.host.E) : Fin _ → B.host.E) i) := by
  have hPr := (base_fields_primes_ok B X).2.1
  have h1 := (topPt_base I l Z h).fr P i (Br.iL (N_m_succ B.R))
  have h2 := tilFr_fr_last (N_m_succ B.R) (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u)
    (fun P : I.Q a => ((TwistPrimes.twist_primes_away I hI).2 u a P.1 P.2).2.1) (DecoF.base _ _ _ _ _) P
  exact h1.trans (congrArg (fun x => algebraMap B.host.E _ (x i)) h2)
end GlobalTheory.Mem.Col2.TopPtModel
