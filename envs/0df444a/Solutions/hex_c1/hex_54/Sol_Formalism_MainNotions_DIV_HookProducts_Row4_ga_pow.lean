-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.Row4.ga_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:37.9786+00:00
-- url     : https://prove2.me/submissions/329b6056-f2f5-4faf-8100-fae31514c074

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Theorems.hex_04.hex_5b.Thm_Formalism_MainNotions_DIV_HookProducts_Row4_ga_le_pol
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.Row4
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.DIV.HookProducts.Row4
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) :
    ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x,
      (Fm.L x i).Ga ≤ x ^ (4 * (max Fm.Ct 5 + 3) + 1) * (Fm.L x i).sc.b := by
  refine ⟨64, fun x hx hx1 i => ?_⟩
  have h := ga_le_pol (Fm.params x hx1 i) (Fm.Gx x i) Fm.GK Fm.GK_nonneg (fun w => Fm.fills x hx1 i w)
    (Formalism.MainNotions.G.Joints.Lit.mertens_bound _) (Fm.sizes x hx1 i)
  have hX : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hCt : (Fm.L x i).Ct = Fm.Ct := Fm.Ct_eq x i
  have hb := Formalism.MainNotions.DIV.Proofs.bPol_le (Fm.sizes x hx1 i) 64 4 (by rw [hX]; norm_num; linarith)
  rw [hX, hCt] at hb
  have e : ((4 : ℕ) : ℝ) * (max Fm.Ct 5 + 3) + 1 = 4 * (max Fm.Ct 5 + 3) + 1 := by norm_num
  rw [e] at hb
  exact h.trans hb
end Formalism.MainNotions.DIV.HookProducts.Row4
