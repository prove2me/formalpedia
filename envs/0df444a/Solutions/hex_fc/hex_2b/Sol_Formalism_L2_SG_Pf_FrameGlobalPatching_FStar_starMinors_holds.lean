-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.starMinors_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:40:04.860493+00:00
-- url     : https://prove2.me/submissions/b534e569-6a86-4ade-8fe5-93f2cd3c1558

import Mathlib
import Definitions.hex_2d.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrame
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
import Theorems.hex_ff.hex_fe.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_lm_sign_ne
import Theorems.hex_5f.hex_38.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_lm_cell
import Theorems.hex_d9.hex_fd.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_starDmin_eq
import Theorems.hex_8a.hex_d2.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_star_frame_cell_minor
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_e0.hex_6e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_leadMinorE_full
import Theorems.hex_53.hex_82.Thm_Formalism_L2_SG_Pf_det_ptMat_ne
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution : StarMinors u u' F0 what₂ := by
  intro γ Z hC
  obtain ⟨w, hγ, w', -, hk, hZ⟩ := hC
  have hs : ∀ l, l ≤ D.R.rS + 1 →
      leadMinorE (ZhatOM (1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E)) l ≠ 0 :=
    fun l hl => FsLA.lm_sign_ne hl
  have c1 := star_frame_cell_minor γ w hγ
  have c2 := FsLA.lm_cell Z w' hZ
  have hdet : ∀ v : Point D.host.E (D.R.rS + 1), leadMinorE (ptMat v) (D.R.rS + 1) ≠ 0 := fun v => by
    rw [FsLA.leadMinorE_full]; exact Formalism.L2.SG.Pf.det_ptMat_ne v
  have hcross : Dmin w D.R.rS * Dmin w' (D.R.rS + 1) = Dmin w' D.R.rS * Dmin w (D.R.rS + 1) := by
    unfold kind at hk
    by_cases h0 : Dmin w D.R.rS = 0
    · rw [if_pos h0] at hk
      have h0' : Dmin w' D.R.rS = 0 := by
        by_contra h; rw [if_neg h] at hk; cases hk
      rw [h0, h0', zero_mul, zero_mul]
    · rw [if_neg h0] at hk
      have h0' : Dmin w' D.R.rS ≠ 0 := by
        intro h; rw [if_pos h] at hk; cases hk
      rw [if_neg h0'] at hk
      have hz := Option.some.inj hk
      unfold zetaOf at hz
      field_simp at hz
      linear_combination hz
  rw [starDmin_eq, starDmin_eq, starDmin_eq, starDmin_eq, ← c1, ← c1, ← c2, ← c2] at hcross
  refine ⟨?_, ?_, ?_⟩
  · rw [← FsLA.leadMinorE_full]
    intro h; apply hdet w'; rw [← c2, h, zero_mul]
  · rw [← FsLA.leadMinorE_full]
    intro h; apply hdet w; rw [← c1, h, zero_mul]
  · rw [← FsLA.leadMinorE_full, ← FsLA.leadMinorE_full]
    have hr := hs D.R.rS (Nat.le_succ _)
    have hr1 := hs (D.R.rS + 1) le_rfl
    apply mul_right_cancel₀ (mul_ne_zero hr hr1)
    linear_combination hcross
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
