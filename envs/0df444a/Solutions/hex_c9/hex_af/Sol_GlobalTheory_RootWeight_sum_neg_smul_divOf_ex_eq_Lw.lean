-- Prove2me | solution 1 for GlobalTheory.RootWeight.sum_neg_smul_divOf_ex_eq_Lw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:08.651016+00:00
-- url     : https://prove2.me/submissions/f05f3e0a-8fb8-4cdf-bc82-a4983e85ef46

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_84.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedBoundaryDivisorSum
import Theorems.hex_b9.hex_1d.Thm_GlobalTheory_RootWeight_wtOf_rootLetter
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_6b.hex_56.Thm_GlobalTheory_RootSum_divOf_root
import Theorems.hex_cc.hex_10.Thm_GlobalTheory_RootSum_rootLetter_bijective
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootWeight
namespace GlobalTheory.RootWeight
theorem _root_.solution : ∀ {D : D7} (O : Setup D) (c : O.s.Comp) (la : D.what₂.Tau → Fin O.N → ℤ),
    ∑ x : DV.Rt D.what₂.Tau O.N, (-la x.1 x.2) • GlobalTheory.ShFam.Pad.divOf (O.Φ.C c) (O.ex x) = O.s.Lw O.L O.Φ c la := by
  intro D O c la
  have hR : O.s.Lw O.L O.Φ c la = -∑ l : GlobalTheory.ShFam.Pad.Letter O.S.Dw,
      (GlobalTheory.AllWt.wtOf O.S.Dw (O.S.wt O.L la) 0).1 (l.1, (l.2 : ℕ)) • (O.Φ.C c).gr l.1 l.2 := rfl
  rw [hR, ← Fintype.sum_bijective (GlobalTheory.RootSum.rootLetter O.S) (GlobalTheory.RootSum.rootLetter_bijective O.S)
    (fun x => (GlobalTheory.AllWt.wtOf O.S.Dw (O.S.wt O.L la) 0).1
        ((GlobalTheory.RootSum.rootLetter O.S x).1, ((GlobalTheory.RootSum.rootLetter O.S x).2 : ℕ)) •
      (O.Φ.C c).gr (GlobalTheory.RootSum.rootLetter O.S x).1 (GlobalTheory.RootSum.rootLetter O.S x).2)
    (fun l : GlobalTheory.ShFam.Pad.Letter O.S.Dw =>
      (GlobalTheory.AllWt.wtOf O.S.Dw (O.S.wt O.L la) 0).1 (l.1, (l.2 : ℕ)) • (O.Φ.C c).gr l.1 l.2) (fun _ => rfl),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hL : GlobalTheory.ShFam.Pad.divOf (O.Φ.C c) (O.ex x) = _ := GlobalTheory.RootSum.divOf_root O.S O.Φ c x
  rw [hL, wtOf_rootLetter, smul_smul, ← neg_smul]
  congr 1
  ring
end GlobalTheory.RootWeight
