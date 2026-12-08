-- Prove2me | solution 3 for GlobalTheory.Cusp.Stages.smul_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:59.937905+00:00
-- url     : https://prove2.me/submissions/3bf70c0c-351b-4cc7-beed-e31e7e9171b9

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Stages
variable {G : Type} [Group G] (Γ : Subgroup G) {N N' : Subgroup G}
variable {Γ} {hn : ∀ p ∈ N, ∀ n ∈ N', p * n * p⁻¹ ∈ N'}
theorem solution (p : pairs Γ hn) (z : N' × N) : (p • z).2 = p.1.2 * z.2 := by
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
