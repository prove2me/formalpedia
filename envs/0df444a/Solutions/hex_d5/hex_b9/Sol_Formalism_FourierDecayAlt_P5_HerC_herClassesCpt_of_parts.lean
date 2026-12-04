-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.herClassesCpt_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:46:05.430615+00:00
-- url     : https://prove2.me/submissions/f653335e-896c-49de-ab88-59969089dce9

import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_ed.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFAllOfTop
import Definitions.hex_15.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualOfAnalytic
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Theorems.hex_20.hex_9e.Thm_Formalism_FourierDecayAlt_P5_HerC_herKc_sliceIn
import Theorems.hex_51.hex_ce.Thm_Formalism_FourierDecayAlt_P5_HerC_herKc_waveK
import Theorems.hex_f3.hex_9f.Thm_Formalism_FourierDecayAlt_P5_HerC_herKc_waveZ
import Theorems.hex_28.hex_7a.Thm_Formalism_FourierDecayAlt_P5_HerC_herKc_jf
import Theorems.hex_ae.hex_3c.Thm_Formalism_FourierDecayAlt_P5_HerA_adjTop_cpt
import Theorems.hex_ce.hex_01.Thm_Formalism_FourierDecayAlt_P5_formSesqOfInt
import Theorems.hex_ce.hex_36.Thm_Formalism_FourierDecayAlt_P5_integral_formula_of_steps
import Theorems.hex_6c.hex_a8.Thm_Formalism_FourierDecayAlt_P5_kappaFibrePos
import Theorems.hex_f2.hex_c8.Thm_Formalism_FourierDecayAlt_P5_ofWordRR
import Theorems.hex_78.hex_5b.Thm_Formalism_FourierDecayAlt_P5_radJFExists
import Theorems.hex_f7.hex_a3.Thm_Formalism_FourierDecayAlt_P5_sfinite_of_isHaarOn
import Theorems.hex_8c.hex_c6.Thm_Formalism_FourierDecayAlt_P5_topDensMeasAll
import Theorems.hex_97.hex_45.Thm_Formalism_FourierDecayAlt_P5_topDensNonnegOfKappa
import Theorems.hex_6b.hex_0f.Thm_Formalism_FourierDecayAlt_P5_topIdentFromParts
import Theorems.hex_d2.hex_11.Thm_Formalism_FourierDecayAlt_P5_topTwistDensOfZeta
import Theorems.hex_9e.hex_71.Thm_Formalism_FourierDecayAlt_P5_xKappaOfNF
import Theorems.hex_e0.hex_ad.Thm_Formalism_FourierDecayAlt_P_actual_zeta_smooth_alt
import Theorems.hex_07.hex_2d.Thm_Formalism_FourierDecayAlt_P_frame_of_admissible_word
import Theorems.hex_79.hex_8b.Thm_Formalism_FourierDecayAlt_P_normal_form_actual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
namespace Formalism.FourierDecayAlt.P5.HerC
theorem _root_.solution (hT : HerCptTopAll) (hSF : StepFormCptAll) : HerClassesCpt := by
  intro Wp Wq _ _ _ _ _ _ S _ _ P z z' π π' X μ L st l0 D A mm hD hl1 hl2 hz hz' hπ hπ' _ _
  obtain ⟨hSD, hFI⟩ := hSF Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ'
  set K := herKc S P z z' π π' L st l0 D with hKdef
  haveI : SFinite μ := sfinite_of_isHaarOn _ μ hD.2.1
  have hAdj : AdjTop (S := S) P z z' π π' μ L st K l0 :=
    adjTop_cpt P z z' π π' X μ L st K l0 hD (hT Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ')
  have hTI := topIdentFromParts (S := S) P z z' π π' X μ L st K l0 hD
    Formalism.FourierDecayAlt.P.frame_of_admissible_word ofWordRR hAdj
  have hXK := xKappaOfNF Formalism.FourierDecayAlt.P.normal_form_actual kappaFibrePos Wp Wq P z z' π π' X μ L st l0 hD
  have hTD := topDensNonnegOfKappa Wp Wq S P z z' π π' X μ L st l0 K hD hl1 hl2 hXK
  have hCor := integral_formula_of_steps Wp Wq S P z z' π π' μ L st l0 K hTI hTD herKc_sliceIn hSD
    (topDensMeasAll Wp Wq S P z z' π π' μ L st K)
  have hTT := topTwistDensOfZeta Formalism.FourierDecayAlt.P.actual_zeta_smooth_alt Wp Wq S P z z' π π' X μ L st l0 K hD
  have hFS := formSesqOfInt Wp Wq S P z z' π π' μ L st l0 _ hFI
  refine ⟨K, hAdj, hTD, ?_, herKc_sliceIn, hSD, herKc_waveK, hFS, hCor, ?_⟩
  · intro w hw s Wv Wv' hW hW' x y hx hy c hc
    exact ⟨herKc_waveZ w hw s Wv Wv' hW hW' x hx, hTT w hw s Wv Wv' hW hW' x y hx hy c hc⟩
  · intro F ε hε hF hC hG
    obtain ⟨Φ, hΦ⟩ := radJFExists Wp Wq P z z' π π' D F hD.1 hz hz' hπ hπ' ⟨hF, ε, hε, hG⟩
    exact ⟨Φ, herKc_jf F ⟨⟨hF, ε, hε, hG⟩, hC⟩ Φ hΦ, hΦ⟩
end Formalism.FourierDecayAlt.P5.HerC
