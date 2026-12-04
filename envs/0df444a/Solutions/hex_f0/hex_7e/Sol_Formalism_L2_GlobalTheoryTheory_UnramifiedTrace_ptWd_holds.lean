-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.ptWd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:53:43.954755+00:00
-- url     : https://prove2.me/submissions/2f52a129-4909-416e-84dd-c24b6c805c5e

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
import Theorems.hex_c5.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_lp_smul_map
import Theorems.hex_6c.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_res_ne
import Theorems.hex_0a.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dn_fwd
import Theorems.hex_ef.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptz_sub
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_09.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mem_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) : PtWd T := by
  rintro v c g _ γ η κ hD x y y' ⟨z, hzx, s, hs, hz, hy⟩ ⟨z', hzx', s', hs', hz', hy'⟩
  obtain ⟨w, hw, hpw⟩ := ptz_sub T z z' s s' hz hz' hy hy'
  have hd : (z - z').1 ∈ T.atT.Pv v • Ld D u 0 (Nat.zero_le _) ((D.fm u).dn 0 v c g) :=
    (T.lv0.pr_ker v _ (z - z')).1 (by rw [map_sub, hzx, hzx', sub_self])
  obtain ⟨t, ht, htd⟩ := (rlv_mem_locP _ _ _).1 (lp_smul_map _ γ.1.1 _ _ (dn_fwd T hD) _ hd)
  have h0 : T.lv0.prk v c (t • w) = 0 := by
    refine (T.lv0.prk_ker v c _).2 ?_
    show t • w.1 ∈ _
    rw [hw, smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mono le_rfl le_sup_left htd)
  rw [T.lv0.prk_smul, hpw, smul_smul] at h0
  have hne : T.atT.res v t * (T.atT.res v s * T.atT.res v s') ≠ 0 :=
    mul_ne_zero (res_ne T ht) (mul_ne_zero (res_ne T hs) (res_ne T hs'))
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hne)
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
