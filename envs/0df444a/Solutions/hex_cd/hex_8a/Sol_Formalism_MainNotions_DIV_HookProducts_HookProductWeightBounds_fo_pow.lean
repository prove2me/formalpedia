-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.fo_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:48:18.205976+00:00
-- url     : https://prove2.me/submissions/674edad5-79e2-4372-9c91-e51a167f4939

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Theorems.hex_c4.hex_02.Thm_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_fo_le_pol
import Theorems.hex_44.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_bPol_le
import Theorems.hex_a2.hex_7f.Thm_Formalism_MainNotions_G_Joints_Lit_mertens_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) :
    ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x,
      (Fm.L x i).Fo ≤ x ^ (9 * (max Fm.Ct 5 + 3) + 1) * (Fm.L x i).sc.b := by
  refine ⟨256, fun x hx hx1 i => ?_⟩
  have h := fo_le_pol (Fm.ex x hx1 i).fdef (Fm.sizes x hx1 i) (Formalism.MainNotions.G.Joints.Lit.mertens_bound _)
  have hX : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hCt : (Fm.L x i).Ct = Fm.Ct := Fm.Ct_eq x i
  have hb := Formalism.MainNotions.DIV.Proofs.bPol_le (Fm.sizes x hx1 i) 256 9 (by rw [hX]; norm_num; linarith)
  rw [hX, hCt] at hb
  have e : ((9 : ℕ) : ℝ) * (max Fm.Ct 5 + 3) + 1 = 9 * (max Fm.Ct 5 + 3) + 1 := by norm_num
  rw [e] at hb
  exact h.trans hb
end Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
