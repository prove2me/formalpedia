-- Prove2me | solution 2 for GlobalTheory.ArchUniq.SchrLip.pairL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:57.98883+00:00
-- url     : https://prove2.me/submissions/bee70875-d01d-48eb-8191-4f1b01bf2918

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_76.hex_e7.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_pairL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]
theorem solution {P : V → V → ℝ} (hP : IsPairing P) (b y : V) : pairL hP b y = P y b := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pairL; first | rfl | simp_all | ring | omega | grind | aesop)
