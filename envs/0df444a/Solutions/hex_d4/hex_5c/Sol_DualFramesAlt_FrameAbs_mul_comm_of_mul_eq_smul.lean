-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.mul_comm_of_mul_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:05.154484+00:00
-- url     : https://prove2.me/submissions/ecd6368a-8368-40f3-bc48-a36d9a4b29ba

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_12.hex_81.Thm_Bl_FirstLemmaB_goal1
import Theorems.hex_52.hex_f1.Thm_Bl_MatrixMapSmul_goal1
import Theorems.hex_fd.hex_1a.Thm_Bl_MatrixMapSub_goal1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution {R : Type*} [CommRing R] {n : ℕ} (P Q : Matrix (Fin n) (Fin n) R)
    (c : R) (hc : c ∈ nonZeroDivisors R) (h : Q * P = c • (1 : Matrix (Fin n) (Fin n) R)) :
    P * Q = c • (1 : Matrix (Fin n) (Fin n) R) := by
  first | exact Bl.FirstLemmaB.goal1 .. | (apply Bl.FirstLemmaB.goal1 <;> assumption) | (intros; apply Bl.FirstLemmaB.goal1 <;> assumption) | (apply @Bl.FirstLemmaB.goal1 <;> assumption) | (intros; apply @Bl.FirstLemmaB.goal1 <;> assumption) | (apply @Bl.FirstLemmaB.goal1 <;> first | assumption | infer_instance) | exact @Bl.FirstLemmaB.goal1 R ‹_› n P Q c hc h | exact @Bl.FirstLemmaB.goal1 R ‹_› n P Q c hc | exact @Bl.FirstLemmaB.goal1 R ‹_› n P Q c | exact @Bl.FirstLemmaB.goal1 R ‹_› n P Q | exact @Bl.FirstLemmaB.goal1 R ‹_› n P | exact @Bl.FirstLemmaB.goal1 R ‹_› n | exact @Bl.FirstLemmaB.goal1 R ‹_› | exact @Bl.FirstLemmaB.goal1 R
end DualFramesAlt.FrameAbs
