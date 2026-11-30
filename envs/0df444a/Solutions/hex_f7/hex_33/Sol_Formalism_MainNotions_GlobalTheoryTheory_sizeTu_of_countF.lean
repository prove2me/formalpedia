-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.sizeTu_of_countF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:34:53.843137+00:00
-- url     : https://prove2.me/submissions/98fe130d-51a1-4df4-ad96-32334064e168

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_b6.hex_79.Thm_Formalism_MainNotions_GlobalTheoryTheory_exists_le_rpow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (heps : 0 < eps) (Fm : FamP eps) (h : Lnk.CountF Fm) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, SizeTu (Fm.L x i) := by
  obtain ⟨C, x0, -, h⟩ := h
  obtain ⟨x1', -, h1⟩ := exists_le_rpow (eps / 100) (by positivity) C
  refine ⟨max x0 x1', fun x hx hxx i u => ?_⟩
  have h2 := (h x (le_trans (le_max_left _ _) hx) i u).2.1
  have h3 := h1 x (le_trans (le_max_right _ _) hx)
  have hL0 : 0 ≤ (Fm.L x i).sc.L :=
    Real.rpow_nonneg (le_trans zero_le_one (Fm.L x i).sc.one_lt_alt.le) _
  have hm0 : 0 ≤ ((Fm.D x i).R.m : ℝ) := Nat.cast_nonneg _
  unfold szTh
  rw [Fm.L_x x i hxx, Fm.L_eps x i]
  calc _ ≤ C * (Fm.D x i).R.m * (Fm.L x i).sc.L := h2
    _ ≤ x ^ (eps / 100) * (Fm.D x i).R.m * (Fm.L x i).sc.L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hm0) hL0
end Formalism.MainNotions.GlobalTheoryTheory
