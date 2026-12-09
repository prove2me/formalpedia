-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.tr_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:01:11.276875+00:00
-- url     : https://prove2.me/submissions/8410493e-8a9c-488f-bb2f-5d649513c776

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Theorems.hex_28.hex_a2.Thm_Formalism_L2_Col_GSD_Ev_sharp_mem
import Theorems.hex_eb.hex_df.Thm_Formalism_L2_Col_GSD_Ev_ip_sharp_ev
import Theorems.hex_bf.hex_47.Thm_Formalism_L2_Col_GSD_Ev_eq_of_ip_ev
import Theorems.hex_70.hex_c0.Thm_Formalism_L2_Col_GSD_Ev_tr_mem_span
import Theorems.hex_23.hex_ed.Thm_Formalism_L2_Col_GSD_Ev_ip_tr_ev
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution (h : S.Ok) (hG : IsUnit E.gram.det) (g : S.G) (ℓ : S.V →ₛₗ[σ] ℂ) (hℓ : ∀ x, ℓ (S.ρ g x) = ℓ x) :
    E.tr g (E.sharp ℓ) = E.sharp ℓ := by
  refine E.eq_of_ip_ev hG (E.tr_mem_span g (E.sharp_mem ℓ)) (E.sharp_mem ℓ) fun x => ?_
  have e : S.ρ g (S.ρ g⁻¹ x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [E.ip_sharp_ev hG]
  conv_lhs => rw [← e]
  rw [E.ip_tr_ev h g (E.sharp_mem ℓ), E.ip_sharp_ev hG, ← hℓ, e]
end Formalism.L2.Col.GSD.Ev
