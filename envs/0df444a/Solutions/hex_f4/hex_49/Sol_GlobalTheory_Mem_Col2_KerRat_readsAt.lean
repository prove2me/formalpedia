-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.readsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:26.648972+00:00
-- url     : https://prove2.me/submissions/302dd3ae-9d48-4386-8c01-fd3d393e3e8e

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChThOkOfColIn
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CharValCompare_T_mem
import Theorems.hex_cf.hex_5b.Thm_GlobalTheory_ColPeriod_cBof_pos
import Theorems.hex_f0.hex_ce.Thm_GlobalTheory_GO_ChRoot_qOf_pos
import Theorems.hex_34.hex_44.Thm_GlobalTheory_GO_ChSrc_jetInVV_trueWt
import Theorems.hex_9e.hex_50.Thm_GlobalTheory_GO_ChSrc_nuEnd_eq
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_KerT_Hyp_g_mem
import Theorems.hex_5a.hex_7c.Thm_GlobalTheory_LvT_Built_Box_inBox_xiAt
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_LvT_Built_KMap_kmap_of_jet
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_LvT_Built_KMap_map_kerOf
import Theorems.hex_88.hex_bc.Thm_GlobalTheory_LvT_Built_KMap_rhoIs
import Theorems.hex_35.hex_79.Thm_GlobalTheory_Mem_Col2_ColIn_A_AA
import Theorems.hex_72.hex_94.Thm_GlobalTheory_MoveCompare_cBof_pos
import Theorems.hex_f5.hex_8a.Thm_GlobalTheory_MoveCompare_degNu_eq
import Theorems.hex_2b.hex_1e.Thm_GlobalTheory_MoveCompare_jetsAll_of_deg
import Theorems.hex_ea.hex_73.Thm_GlobalTheory_MoveCompare_jetsIn_iff
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Proof_NarrowJetMoments_g_mem
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open GlobalTheory.Mem GlobalTheory.Mem.Chr Formalism.MainNotions
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution (h : I.Ok) (hJ : I.JetsIn) (u : B.Word) (a : I.ι) (hI : (I.chIn u a).Ok) {i : ℕ} (hi : i < B.R.m)
    (hLa : I.A.LaHyp (B.R.N i) (B.R.N (i + 1)) (I.Sb a u)) (hE : I.A.ESmooth (B.R.N i) (B.R.N (i + 1))) :
    ReadsAt B.fields.emb B.embLL hI (kTrue I u a) i := by
  intro c c' F
  obtain ⟨hX, hPr, -⟩ := base_fields_primes_ok B X
  have h0 : I.A.AA ≠ ⊥ := by
    rw [I.A_AA, Ne, FractionalIdeal.coeToSubmodule_eq_bot]
    refine inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 fun h0 => ?_)
    have h1 := B.host.𝔟_spec.1
    rw [h0, Ideal.bot_mul] at h1
    exact (differentIdeal_ne_bot : differentIdeal (𝓞 B.host.K) (𝓞 B.host.E) ≠ ⊥) h1
  refine LvT.Built.KMap.kmap_of_jet (X := B.fields) _ B.embLL hI (B.hcW u) hi c c' F _ ?_
  have hV := ChSrc.jetInVV_trueWt (X := B.fields) (B.hcW u) hi
  have e := ChSrc.nuEnd_eq (Pr := B.primes X) B.wts u hi
  have key := fun (p : PtAt B.R I.sel (I.tup a) (I.cst a) u i) (p' : PtAt B.R I.sel (I.tup a) (I.cst a) u (i + 1)) =>
    LvT.Built.KMap.map_kerOf I.A (I.Sb a u) (rowSG (B.primes X) I.sel (I.tup a))
      (pow_pos (Finset.prod_pos fun P _ => ChRoot.qOf_pos P.1) _ : 0 < cAof I.sel (I.tup a) (I.cst a))
      (MoveCompare.cBof_pos hPr I.sel (I.tup a) (I.cst a) u) I.sel (mUof (R := B.R) I.Ch (I.tup a) i)
      (muAtT (R := B.R) I.Ch I.sel (I.tup a) (I.cst a) i) (B.wts.lamTrue u i) (B.wts.lamTrue u (i + 1))
      (nuLast (Pr := B.primes X) B.wts u i) (e ▸ hV) hLa h0 hE (frsF I.sel (I.tup a) p.1.1) (frsF I.sel (I.tup a) p'.1.1)
      ⟨p.1.1.deco.2.lat, p.1.1.deco.2.uni⟩ ⟨p'.1.1.deco.2.lat, p'.1.1.deco.2.uni⟩
      ((MoveCompare.jetsIn_iff _ _ _ _ _ _ _ (MoveCompare.degNu_eq (Pr := B.primes X) B.wts u hi) _ _).2
        (MoveCompare.jetsAll_of_deg _ _ _ _ _ (hJ a u i hi) (MoveCompare.cBof_pos hPr _ _ _ u)
          ⟨p.1.1.deco.2.lat, p.1.1.deco.2.uni⟩ ⟨p'.1.1.deco.2.lat, p'.1.1.deco.2.uni⟩))
      (LvT.Built.Box.inBox_xiAt _ _ _ I.Ch I.sel _ _ _ _ _ _ u i hX hPr h.sel_ok (h.T_mem u) h.g_mem (h.idx_ok a) hi
        ⟨_, _, _, _, h.ch_tied⟩ c.1 c'.1 p p') F
  refine (key (GStep.rep _ c) (GStep.rep _ c')).trans ?_
  rw [← LvT.Built.KMap.rhoIs I h a u hi c.1 (GStep.rep _ c) c'.1 (GStep.rep _ c'), ← e]
  rfl
end GlobalTheory.Mem.Col2.KerRat
