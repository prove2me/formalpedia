-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.kronFun_qExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T15:58:54.871049+00:00
-- url     : https://prove2.me/submissions/62292998-1e21-465b-b2ea-b9fe287f5a6c

import Mathlib
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
import Definitions.hex_84.hex_27.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModEisInt
import Definitions.hex_7c.hex_aa.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDeltaInt
import Definitions.hex_56.hex_6d.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CoeffRescaleExpandOfNotDvd
import Definitions.hex_33.hex_28.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModEvalSer
import Definitions.hex_86.hex_4e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModEvalMF
import Definitions.hex_a6.hex_a6.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQExpEq
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_f6.hex_83.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGmForm
import Definitions.hex_03.hex_7b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGmQ
import Definitions.hex_44.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_IsIntegralOfRoot
import Definitions.hex_d9.hex_de.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFrobSer
import Definitions.hex_59.hex_8c.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModKronSer
import Definitions.hex_7a.hex_a8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModKronPt
import Theorems.hex_3c.hex_4c.Thm_P2M_ReciprocityTheory_ChartRestriction_L1_Gm_isMF__25d25372ce7e
import Theorems.hex_06.hex_59.Thm_ReciprocityTheory_ChartRestriction_L1_kronFun_isMF
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_L1_aC_conv
import Theorems.hex_0d.hex_43.Thm_ReciprocityTheory_ChartRestriction_L1_dC_conv
import Theorems.hex_f3.hex_6f.Thm_ReciprocityTheory_ChartRestriction_L1_aC_ev
import Theorems.hex_5b.hex_cb.Thm_ReciprocityTheory_ChartRestriction_L1_dC_ev
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_8b.hex_ff.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_sub
import Theorems.hex_3c.hex_85.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_add
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_bd.hex_b0.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_pow
import Theorems.hex_8c.hex_23.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_sub
import Theorems.hex_b6.hex_41.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_add
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_23.hex_3c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_pow
import Theorems.hex_25.hex_ed.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_sub
import Theorems.hex_d7.hex_fc.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_add
import Theorems.hex_f4.hex_e4.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_conv
import Theorems.hex_c1.hex_b6.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_ev_eq
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_b5.hex_6e.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_pow
import Theorems.hex_fa.hex_4b.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_qExp_eq
import Theorems.hex_d2.hex_9a.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_sub
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_ca.hex_77.Thm_ReciprocityTheory_ChartRestriction_L1_ev_add
import Theorems.hex_95.hex_15.Thm_ReciprocityTheory_ChartRestriction_L1_ev_mul
import Theorems.hex_d5.hex_c0.Thm_ReciprocityTheory_ChartRestriction_L1_ev_pow
import Theorems.hex_46.hex_57.Thm_ReciprocityTheory_ChartRestriction_L1_ev_sub
import Theorems.hex_fc.hex_8a.Thm_ReciprocityTheory_ChartRestriction_L1_qm_one_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane MatrixGroups CongruenceSubgroup Manifold
open ModularForm EisensteinSeries ModularFormClass UpperHalfPlane Formalism.L2.Th1.CM
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {p : ℕ} (hp : p.Prime) :
    qExpansion 1 (kronFun p) = qExpansion 1 (Gm p) + (aC * dC ^ p - aC ^ p * dC) ^ 2 := by
  have hq : ∀ τ : ℍ, ‖qm 1 τ‖ < 1 := fun τ => by
    rw [qm_one_eq]
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  have hG := Gm_isMF' hp
  have c1 : Conv (aC * dC ^ p) := aC_conv.mul (dC_conv.pow p)
  have c2 : Conv (aC ^ p * dC) := (aC_conv.pow p).mul dC_conv
  have c3 : Conv (aC * dC ^ p - aC ^ p * dC) := c1.sub c2
  apply (kronFun_isMF hp).qExp_eq (hG.conv.add (c3.pow 2))
  intro τ
  rw [ev_add hG.conv (c3.pow 2) (hq τ), hG.ev_eq τ, ev_pow c3 2 (hq τ), ev_sub c1 c2 (hq τ),
    ev_mul aC_conv (dC_conv.pow p) (hq τ), ev_pow dC_conv p (hq τ), ev_mul (aC_conv.pow p) dC_conv (hq τ),
    ev_pow aC_conv p (hq τ), aC_ev, dC_ev]
  rfl
end ReciprocityTheory.ChartRestriction.L1
