-- Prove2me | solution 1 for GlobalTheory.Unfold.Inter.cramer_last
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:54.138205+00:00
-- url     : https://prove2.me/submissions/fd3cc8bd-7559-4310-a0ae-a1af94ffc0ff

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
import Theorems.hex_26.hex_5a.Thm_GlobalTheory_Unfold_Inter_pair_comb
import Theorems.hex_a6.hex_4c.Thm_GlobalTheory_Unfold_Inter_pair_comb_self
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
theorem solution (F : FlagG S r T) (F' : FlagG S r T') (c c' : Fin (r + 1) → E)
    (h : pair F (comb F c + comb F' c') = 0) :
    (Zhat F F').det • c' = fun b => (Zhat F F').adjugate b (Fin.last r) * (c (Fin.last r) * T) := by
  rw [map_add, pair_comb_self, pair_comb] at h
  have h2 : (Zhat F F').mulVec c' = Pi.single (Fin.last r) (c (Fin.last r) * T) := by
    rw [eq_neg_of_add_eq_zero_right h, ← Pi.single_neg, neg_neg]
  have h3 := congrArg ((Zhat F F').adjugate.mulVec) h2
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h3
  rw [h3]
  ext b
  simp [Matrix.mulVec_single]
