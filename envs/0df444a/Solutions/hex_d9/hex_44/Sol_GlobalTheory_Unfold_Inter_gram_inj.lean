-- Prove2me | solution 1 for GlobalTheory.Unfold.Inter.gram_inj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:25:37.370152+00:00
-- url     : https://prove2.me/submissions/5630e147-54f4-4f56-aebf-1b8f8889de78

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
import Theorems.hex_f2.hex_7a.Thm_GlobalTheory_Unfold_Inter_cramer_last
import Theorems.hex_51.hex_c3.Thm_GlobalTheory_Unfold_Inter_dl_adj
import Theorems.hex_bc.hex_a7.Thm_GlobalTheory_Unfold_Inter_dl_swap
import Theorems.hex_21.hex_4b.Thm_GlobalTheory_Unfold_Inter_dl_top
import Theorems.hex_9b.hex_f8.Thm_GlobalTheory_Unfold_Inter_zhat_swap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Inter
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
theorem solution (F : FlagG S r T) (F' : FlagG S r T') (hD : (Zhat F F').det ≠ 0) (hG : Gflag F F' ≠ 0)
    (c c' : Fin (r + 1) → E) (h : pair F (comb F c + comb F' c') = 0)
    (h' : pair F' (comb F c + comb F' c') = 0) : c = 0 ∧ c' = 0 := by
  have e1 := cramer_last F F' c c' h
  have e2 := cramer_last F' F c' c (by rw [add_comm (comb F' c')]; exact h')
  have hD' : (Zhat F' F).det ≠ 0 := by
    rw [zhat_swap F F', Matrix.det_conjTranspose]; exact star_ne_zero.mpr hD
  have f1 := congrFun e1 (Fin.last r)
  have f2 := congrFun e2 (Fin.last r)
  simp only [Pi.smul_apply, smul_eq_mul, dl_adj] at f1 f2
  rw [← dl_top] at f1 f2
  rw [dl_swap F F', dl_swap F F'] at f2
  have hc : c (Fin.last r) = 0 := by
    have : c (Fin.last r) * Gflag F F' = 0 := by
      unfold Gflag
      linear_combination (Dl F F' (r + 1)) * f2 + star (Dl F F' r) * T' * f1
    exact (mul_eq_zero.mp this).resolve_right hG
  have hc' : c' = 0 := by
    rw [hc] at e1
    simp only [zero_mul, mul_zero] at e1
    exact (smul_eq_zero.mp e1).resolve_left hD
  refine ⟨?_, hc'⟩
  rw [hc'] at e2
  simp only [Pi.zero_apply, zero_mul, mul_zero] at e2
  exact (smul_eq_zero.mp e2).resolve_left hD'
