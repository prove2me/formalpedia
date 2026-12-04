-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.fl_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:02.100371+00:00
-- url     : https://prove2.me/submissions/1b300fe9-ead7-4a56-a7f0-e7164b1adc82

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Theorems.hex_b8.hex_25.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_psiStar_cont
import Theorems.hex_eb.hex_10.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_cont2
import Theorems.hex_0d.hex_83.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_dom
import Theorems.hex_f2.hex_45.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_sgs_GV
import Theorems.hex_0d.hex_07.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_isClosed_inSS
import Theorems.hex_f8.hex_3f.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_sgs_contOn
import Theorems.hex_f6.hex_4f.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_continuous_xi__d423a3ea5352
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_67.hex_8c.Thm_Formalism_FourierDecayAlt_P_B5_ae_inSS
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_70.hex_2a.Thm_Formalism_FourierDecayAlt_P_B6_ae_inSS
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_72.hex_09.Thm_Formalism_FourierDecayAlt_P_B6_inv_continuousOn
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_B7_ae_inSS
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_62.hex_9d.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_ae_inSS
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_94.hex_e5.Thm_Formalism_FourierDecayAlt_P_PositiveOrbitOpen_sgs_GV
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_5d.hex_bc.Thm_Formalism_FourierDecayAlt_P_TBBx2_ae_inSS
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (hd : ∀ i, d i ≠ 0)
    (H : B.Mat k (p + ρ) → (Wq →L[ℂ] Wp)) (hHc : ContinuousOn H {x | x ∈ B.GV k (p + ρ) ∧ U.DjU k p ρ x ≠ 0})
    (g : B.Mat k ρ) (hg : g ∈ B.GV k ρ) :
    AEStronglyMeasurable (FL Bj (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') σ d H g)
      (Bj.μSS.prod (U.muXi k p 0 ρ σ)) := by
  set S : Set (B.SS k ρ × U.Xi k p 0 ρ σ) := {q | Bj.inSS q.1} with hSdef
  have hS : IsClosed S := (isClosed_inSS Bj).preimage continuous_fst
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bj.haarW
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bj.haarN
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bj.haarW'
  have hae : ∀ᵐ q ∂(Bj.μSS.prod (U.muXi k p 0 ρ σ)), q ∈ S :=
    Measure.quasiMeasurePreserving_fst.ae (Formalism.FourierDecayAlt.P.Dx2.OrbJ.ae_inSS Bj)
  have hsgs : ContinuousOn (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => B.sgs q.1 g) S :=
    (sgs_contOn Bj g).comp continuous_fst.continuousOn (fun q hq => hq)
  have hpair : ContinuousOn (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => (q.2, B.sgs q.1 g)) S :=
    continuous_snd.continuousOn.prodMk hsgs
  have hga : ContinuousOn (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => U.gaXi k ρ σ d q.2 (fun a => a.elim0) (B.sgs q.1 g)) S :=
    ContinuousOn.comp (g := fun r : U.Xi k p 0 ρ σ × B.Mat k ρ => U.gaXi k ρ σ d r.1 (fun a => a.elim0) r.2)
      (f := fun q : B.SS k ρ × U.Xi k p 0 ρ σ => (q.2, B.sgs q.1 g))
      (gaXi_cont2 σ d _).continuousOn hpair (Set.mapsTo_univ _ _)
  have hH : ContinuousOn (fun q : B.SS k ρ × U.Xi k p 0 ρ σ =>
      H (U.gaXi k ρ σ d q.2 (fun a => a.elim0) (B.sgs q.1 g))) S :=
    ContinuousOn.comp (g := H) (f := fun q : B.SS k ρ × U.Xi k p 0 ρ σ =>
      U.gaXi k ρ σ d q.2 (fun a => a.elim0) (B.sgs q.1 g)) hHc hga
      (fun q hq => gaXi_dom σ d hd q.2 _ (sgs_GV hq hg))
  have hps : Continuous (fun q : B.SS k ρ × U.Xi k p 0 ρ σ =>
      U.psiStar k ρ σ (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') q.2) :=
    (psiStar_cont σ _ _).comp continuous_snd
  have hc1' : Continuous (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => q.1.1.1) := continuous_fst.fst.fst
  have hc3' : Continuous (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => q.1.2.1) := continuous_fst.snd.fst
  have hc1 : ContinuousOn (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => (Matrix.of q.1.1.1 : B.Mat k ρ)) S :=
    hc1'.continuousOn
  have hc3 : ContinuousOn (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => (Matrix.of q.1.2.1 : B.Mat k ρ)) S :=
    hc3'.continuousOn
  have hπ : ContinuousOn (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => Bj.π (Matrix.of q.1.1.1)) S :=
    ContinuousOn.comp (g := Bj.π) (f := fun q : B.SS k ρ × U.Xi k p 0 ρ σ => (Matrix.of q.1.1.1 : B.Mat k ρ))
      Bj.π_cont hc1 (fun q hq => hq.1)
  have hinv3 : ContinuousOn (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => (Matrix.of q.1.2.1 : B.Mat k ρ)⁻¹) S :=
    ContinuousOn.comp (g := fun g : B.Mat k ρ => g⁻¹)
      (f := fun q : B.SS k ρ × U.Xi k p 0 ρ σ => (Matrix.of q.1.2.1 : B.Mat k ρ))
      (Formalism.FourierDecayAlt.P.B6.inv_continuousOn k ρ) hc3 (fun q hq => hq.2.2.1.1)
  have hπ' : ContinuousOn (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => Bj.π' (Matrix.of q.1.2.1 : B.Mat k ρ)⁻¹) S :=
    Bj.π'_cont.comp hinv3 (fun q hq => Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hq.2.2.1)
  have hxi : Continuous (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => JF.xiP Bj q.1) := (continuous_xi₂ Bj).comp continuous_fst
  have hcont : ContinuousOn (FL Bj (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') σ d H g) S := by
    unfold FL
    exact hxi.continuousOn.smul (hπ.clm_comp ((hps.continuousOn.smul hH).clm_comp hπ'))
  have : BorelSpace (Mt k ρ × Mt k ρ) := Prod.borelSpace
  have : BorelSpace (B.SS k ρ) := Prod.borelSpace
  have : BorelSpace ((G.UT p → ℂ) × (Fin p → ℝ)) := Prod.borelSpace
  have : BorelSpace (U.RC k p ρ) := Prod.borelSpace
  have : BorelSpace (U.RC k p ρ × U.RC k p ρ) := Prod.borelSpace
  have : BorelSpace ((Fin 0 → Fin p → ℂ) × (Fin p → Fin 0 → ℂ)) := Prod.borelSpace
  have : BorelSpace ((U.LW σ → ℂ) × (G.UT p → ℂ)) := Prod.borelSpace
  have : BorelSpace (U.XiH p 0 σ) := Prod.borelSpace
  have : BorelSpace (U.Xi k p 0 ρ σ) := Prod.borelSpace
  have : BorelSpace (B.SS k ρ × U.Xi k p 0 ρ σ) := Prod.borelSpace
  have h1 := hcont.aestronglyMeasurable (μ := Bj.μSS.prod (U.muXi k p 0 ρ σ)) hS.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h1
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
