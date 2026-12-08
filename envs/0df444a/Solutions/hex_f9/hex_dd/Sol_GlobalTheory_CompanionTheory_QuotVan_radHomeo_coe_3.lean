-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.QuotVan.radHomeo_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:09:30.61448+00:00
-- url     : https://prove2.me/submissions/a7d25fc5-dcb4-422b-90ca-2efb9b227d0f

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}
theorem solution (hW : W₁ ≤ W₂) (X : nilrad W₁ W₂) :
    (((radHomeo hW X : (uniRad hW).subgroupOf (flagStab W₁ W₂)) : flagStab W₁ W₂) : GL (Fin n) ℂ) = uOf hW X := by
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
  | (try unfold uOf; first | rfl | simp_all | ring | omega | grind | aesop)
