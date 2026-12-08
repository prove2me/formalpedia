-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_one_rest
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:19:39.272084+00:00
-- url     : https://prove2.me/submissions/2bcaf2fe-482c-4e92-a8b2-5c10e684b367

import Mathlib
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMMemFramesEIff
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free
variable {K : Type} [Zero K] [One K] {M : ℕ} (A : Matrix (Fin M) (Fin M) K)
theorem solution (j : Fin M) : hypOne A 1 j.succ.succ = 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold j.succ.succ; first | rfl | omega | ring | norm_num | simp_all | grind)
