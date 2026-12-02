-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.phiC_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:08:54.754286+00:00
-- url     : https://prove2.me/submissions/69bbf627-96e6-4529-99e3-0d61df357d24

import Definitions.hex_20.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UTransEMp
import Definitions.hex_7d.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdPermThree
import Theorems.hex_c6.hex_45.Thm_Formalism_FourierDecayAlt_P_PBM_measurePreserving_prod_perm_one
import Theorems.hex_47.hex_76.Thm_Formalism_FourierDecayAlt_P_PBM_measurePreserving_prod_perm_two
import Theorems.hex_ae.hex_97.Thm_Formalism_FourierDecayAlt_P_PBM_measurePreserving_prod_perm_three
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_5e.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_dropE_mp
import Theorems.hex_c6.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_probT
import Theorems.hex_52.hex_19.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_reindex_mp
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_5a.hex_70.Thm_Formalism_FourierDecayAlt_P_PBM_rnAct_mp
import Theorems.hex_e2.hex_9b.Thm_Formalism_FourierDecayAlt_P_PBM_uTransE_mp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ} (σ : Equiv.Perm (Fin r)) (y1 y1' : B.Mat k 0)
  (A : (C2.Lstidx σ.symm → ℂ) → Matrix (Fin r) (Fin r) ℂ) (hA : ∀ x, A x ∈ C2.UTset r)
  (hAc : ∀ i j, Measurable fun x => A x i j) (hAi : ∀ i j, Measurable fun x => (A x)⁻¹ i j)
include hA hAc hAi
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (hy1 : y1 ∈ B.GV k 0) (hy1' : y1' ∈ B.GV k 0) :
    MeasurePreserving (phiC σ y1 y1' A) ((volume : Measure (C2.Lstidx σ.symm → ℂ)).prod (U.muXi k r 0 0 σ))
      ((QN k r).prod (QN k r)) := by
  have := Dx2.SL.probT r

  have hin : MeasurePreserving (fun t : U.XiH r 0 σ => (fun q => t.2.1 (StabilizerDisintegration.UC.iota σ q), t.2.2))
      (U.muXiH r 0 σ) ((volume : Measure (C2.LPidx σ.symm → ℂ)).prod (volume : Measure (G.UT r → ℂ))) := by
    have h1 := Dx2.SL.dropE_mp ((Fin 0 → Fin r → ℂ) × (Fin r → Fin 0 → ℂ)) ((U.LW σ → ℂ) × (G.UT r → ℂ))
      volume ((volume : Measure (U.LW σ → ℂ)).prod volume)
    have h2 : MeasurePreserving (Prod.map (fun (y : U.LW σ → ℂ) (q : C2.LPidx σ.symm) => y (StabilizerDisintegration.UC.iota σ q)) id)
        ((volume : Measure (U.LW σ → ℂ)).prod (volume : Measure (G.UT r → ℂ)))
        ((volume : Measure (C2.LPidx σ.symm → ℂ)).prod volume) :=
      (Dx2.SL.reindex_mp (StabilizerDisintegration.UC.iota σ)).prod (MeasurePreserving.id _)
    have := h2.comp h1
    unfold U.muXiH
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod (α := U.LW σ → ℂ)]
    convert this using 1
    funext t
    rfl
  have hA' : MeasurePreserving
      (fun p : (C2.Lstidx σ.symm → ℂ) × U.Xi k r 0 0 σ =>
        (p.1, (p.2.1, (fun q => p.2.2.2.1 (StabilizerDisintegration.UC.iota σ q), p.2.2.2.2))))
      ((volume : Measure (C2.Lstidx σ.symm → ℂ)).prod (U.muXi k r 0 0 σ))
      ((volume : Measure (C2.Lstidx σ.symm → ℂ)).prod (((U.muRC k r 0).prod (U.muRC k r 0)).prod
        ((volume : Measure (C2.LPidx σ.symm → ℂ)).prod (volume : Measure (G.UT r → ℂ))))) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod hin)
  have hC := measurePreserving_prod_perm_one (volume : Measure (C2.Lstidx σ.symm → ℂ)) ((U.muRC k r 0).prod (U.muRC k r 0))
    (volume : Measure (C2.LPidx σ.symm → ℂ)) (volume : Measure (G.UT r → ℂ))
  have hD : MeasurePreserving (Prod.map (uTransE A hA hAc hAi) id)
      (((volume : Measure (C2.Lstidx σ.symm → ℂ)).prod (volume : Measure (G.UT r → ℂ))).prod
        ((volume : Measure (C2.LPidx σ.symm → ℂ)).prod ((U.muRC k r 0).prod (U.muRC k r 0))))
      (((volume : Measure (C2.Lstidx σ.symm → ℂ)).prod (volume : Measure (G.UT r → ℂ))).prod
        ((volume : Measure (C2.LPidx σ.symm → ℂ)).prod ((U.muRC k r 0).prod (U.muRC k r 0)))) :=
    (uTransE_mp A hA hAc hAi _).prod (MeasurePreserving.id _)
  have hE := measurePreserving_prod_perm_two (volume : Measure (C2.Lstidx σ.symm → ℂ)) (volume : Measure (G.UT r → ℂ))
    (volume : Measure (C2.LPidx σ.symm → ℂ)) ((U.muRC k r 0).prod (U.muRC k r 0))
  have hF : MeasurePreserving
      (Prod.map (StabilizerDisintegration.UC.fSp σ.symm) (Prod.map (Prod.map (rnAct (j := r) y1) (rnAct (j := r) y1')) id))
      (((volume : Measure (C2.Lstidx σ.symm → ℂ)).prod (volume : Measure (C2.LPidx σ.symm → ℂ))).prod
        (((U.muRC k r 0).prod (U.muRC k r 0)).prod (volume : Measure (G.UT r → ℂ))))
      ((volume : Measure (G.UT r → ℂ)).prod (((U.muRC k r 0).prod (U.muRC k r 0)).prod
        (volume : Measure (G.UT r → ℂ)))) := by
    refine MeasurePreserving.prod ?_ (((rnAct_mp y1 hy1).prod (rnAct_mp y1' hy1')).prod (MeasurePreserving.id _))
    have := StabilizerDisintegration.UC.fSp_mp σ.symm
    rw [Measure.volume_eq_prod] at this
    exact this
  have hG := measurePreserving_prod_perm_three (volume : Measure (G.UT r → ℂ)) (U.muRC k r 0) (U.muRC k r 0) (volume : Measure (G.UT r → ℂ))
  have := hG.comp (hF.comp (hE.comp (hD.comp (hC.comp hA'))))
  unfold QN
  convert this using 1
  funext p
  rfl
end Formalism.FourierDecayAlt.P.PBM
