-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.sum_max_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:57:00.247301+00:00
-- url     : https://prove2.me/submissions/073503b5-fe91-44fd-891a-c3be1ea78d26

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
import Theorems.hex_48.hex_1d.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_sum_sym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId.Unique
theorem _root_.solution (σ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    ∑ p ∈ prs n, max (v (σ p.1)) (v (σ p.2)) = ∑ p ∈ prs n, max (v p.1) (v p.2) := by
  have e1 := sum_sym (fun a b => max (v (σ a)) (v (σ b))) (fun a b => max_comm _ _)
  have e2 := sum_sym (fun a b => max (v a) (v b)) (fun a b => max_comm _ _)
  have e3 : ∑ a, ∑ b, max (v (σ a)) (v (σ b)) = ∑ a, ∑ b, max (v a) (v b) := by
    rw [← Equiv.sum_comp σ (fun a => ∑ b, max (v a) (v b))]
    exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp σ (fun b => max (v (σ a)) (v b))
  have e4 : ∑ a, max (v (σ a)) (v (σ a)) = ∑ a, max (v a) (v a) :=
    Equiv.sum_comp σ (fun a => max (v a) (v a))
  linarith
end GlobalTheory.CompanionTheory.CoefId.Unique
