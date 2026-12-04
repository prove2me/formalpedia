-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.upIncInt0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:48:40.2384+00:00
-- url     : https://prove2.me/submissions/fbbc4427-0180-44d9-8e53-0a15117425a7

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
import Theorems.hex_be.hex_43.Thm_PI_UnitaryGroupMassFormula_IAT_bases0
import Theorems.hex_72.hex_46.Thm_PI_UnitaryGroupMassFormula_IAT_chi_inv_int
import Theorems.hex_76.hex_a6.Thm_PI_UnitaryGroupMassFormula_IAT_valSc_smul
import Theorems.hex_ef.hex_37.Thm_PI_UnitaryGroupMassFormula_IAT_valSc_tr
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_25.hex_35.Thm_Formalism_L2_Forms_Forms0_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_19.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_embedding_conj_compat
import Theorems.hex_1a.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_is_translate_inverse
import Theorems.hex_17.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_embedding_conj_compat
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical
  IsDedekindDomain Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) (hC : LocalLatticeBases.ChiFin0 T) (hL : UpLatLoc0 T) : UpIncInt0 T := by
  intro w hw hs v c x hx h hh
  obtain ⟨z, rfl⟩ := T.lv0.pr_surj v c x
  obtain ⟨γ, η, κ, h1, h2, h3, h4, -, h6⟩ := T.up_natural_level_zero v c z hx
  have e : (D.fm u).upT 0 v c (T.lv0.pr v c z) h = fun s =>
      ((((T.cls0.lev.chi κ)⁻¹ : ℂˣ)) : ℂ) * h (T.val0.eY.symm (frameTranslate (embT D) (fun τ x => embedding_conj_compat D τ x) γ.1⁻¹
        ((UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _))).inv_mem γ.2) (T.val0.eY s))) :=
    funext fun s => h6 h s _ (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.is_translate_inverse T γ s)
  rw [e]
  obtain ⟨r, hr, her⟩ := chi_inv_int T hC w κ
  rw [← her]
  refine valSc_smul T w c _ r hr (valSc_tr T w c h _ _ fun B hB => ?_)
  obtain ⟨B₂, hB₂⟩ := (bases0 T ((D.fm u).up 0 v c (T.lv0.pr v c z))).1
  obtain ⟨B', hB'⟩ := (bases0 T ((D.fm u).up 0 v c (T.lv0.pr v c z))).2 v
  obtain ⟨P, hP, hPe⟩ := hh B₂ B' hB₂ hB'
  exact ⟨_, P, hP, hPe, fun τ => hL w hw hs v c z hx γ η κ h1 h2 h3 h4 B B₂ B' hB hB₂ hB' τ⟩
end PI.UnitaryGroupMassFormula.IAT
