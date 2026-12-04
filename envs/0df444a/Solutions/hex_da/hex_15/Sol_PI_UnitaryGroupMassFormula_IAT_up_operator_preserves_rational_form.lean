-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.up_operator_preserves_rational_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:51:10.054602+00:00
-- url     : https://prove2.me/submissions/b23db852-34be-4b6f-aa09-058f5326fde6

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_99.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DownOperatorPreservesRationalForm
import Theorems.hex_6d.hex_30.Thm_PI_UnitaryGroupMassFormula_IAT_ratC_sum
import Theorems.hex_6c.hex_fc.Thm_PI_UnitaryGroupMassFormula_IAT_ratC_tr
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_25.hex_35.Thm_Formalism_L2_Forms_Forms0_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_58.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_U_op_preserves_forms_zero
import Theorems.hex_19.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_embedding_conj_compat
import Theorems.hex_1a.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_is_translate_inverse
import Theorems.hex_17.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_embedding_conj_compat
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e6.hex_f5.Thm_PI_UnitaryGroupMassFormula_IAT_uop_apply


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) (hC : LocalLatticeBases.ChiFin0 T) (v : (D.mem u).A.vT) (x : Vl D u 0) :
    ∃ y, (D.fm u).emb 0 y = Uop D u 0 v ((D.fm u).emb 0 x) := by
  have hx := (T.val0.rat ((D.fm u).emb 0 x)).1 ⟨x, rfl⟩
  refine (T.val0.rat _).2 ⟨Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.U_op_preserves_forms_zero T v _ hx.1, fun c => ?_⟩
  show RatC T _
  rw [uop_apply]
  refine ratC_sum T _ _ fun y hy => ?_
  obtain ⟨z, rfl⟩ := T.lv0.pr_surj v c y
  obtain ⟨γ, η, κ, -, -, -, -, -, h6⟩ := T.up_natural_level_zero v c z (Finset.mem_filter.1 hy).2
  have e : (D.fm u).upT 0 v c (T.lv0.pr v c z) ((D.fm u).emb 0 x ((D.fm u).up 0 v c (T.lv0.pr v c z))) = fun s =>
      ((((T.cls0.lev.chi κ)⁻¹ : ℂˣ)) : ℂ) * (D.fm u).emb 0 x ((D.fm u).up 0 v c (T.lv0.pr v c z))
        (T.val0.eY.symm (frameTranslate (embT D) (fun τ x => embedding_conj_compat D τ x) γ.1⁻¹
          ((UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _))).inv_mem γ.2) (T.val0.eY s))) :=
    funext fun s => h6 _ s _ (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.is_translate_inverse T γ s)
  rw [e]
  exact ratC_tr T hC γ κ _ (hx.2 _)
end PI.UnitaryGroupMassFormula.IAT
