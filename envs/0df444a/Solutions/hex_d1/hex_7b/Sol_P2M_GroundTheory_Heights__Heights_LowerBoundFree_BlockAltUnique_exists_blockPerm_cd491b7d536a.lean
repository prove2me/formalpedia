-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_exists_blockPerm_cd491b7d536a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:38:14.475883+00:00
-- url     : https://prove2.me/submissions/752a4722-138b-4863-88de-9c1e71a77fdb

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
import Theorems.hex_fc.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_mapDomain_weylAct_apply_431aabe41fd5
import Theorems.hex_fe.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_apply_66edfa951eb0
import Theorems.hex_ef.hex_81.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_bounds_6cb5c00e8008

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
theorem _root_.solution (hj : j ≤ N) (b : Ψ × Fin N →₀ ℕ)
    (hinj : ∀ τ (i k : Fin N), ((i : ℕ) < j ↔ (k : ℕ) < j) → b (τ, i) = b (τ, k) → i = k)
    (hdeg : b.degree = (rhoBlock Ψ N j).degree) :
    ∃ w, IsBlockPerm Ψ N j w ∧ Finsupp.mapDomain (weylAct Ψ N w) b = rhoBlock Ψ N j := by
  have hb := bounds Ψ N j hj b hinj hdeg
  have hf_blk : ∀ τ i, ((matchIndex Ψ N j hj b τ i : ℕ) < j ↔ (i : ℕ) < j) := by
    intro τ i
    have := hb τ i
    have := i.isLt
    simp only [matchIndex]
    split_ifs at * <;> omega
  have hf_rho : ∀ τ i, rhoBlock Ψ N j (τ, matchIndex Ψ N j hj b τ i) = b (τ, i) := by
    intro τ i
    have := hb τ i
    have := i.isLt
    rw [rhoBlock_apply]
    simp only [matchIndex]
    split_ifs at * <;> omega
  have hf_inj : ∀ τ, Function.Injective (matchIndex Ψ N j hj b τ) := by
    intro τ i k hik
    apply hinj τ i k (by rw [← hf_blk τ i, ← hf_blk τ k, hik])
    rw [← hf_rho τ i, ← hf_rho τ k, hik]
  refine ⟨fun τ => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hf_inj τ)), fun τ i => hf_blk τ i, ?_⟩
  ext ⟨τ, m⟩
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_bijective.1 (hf_inj τ)).2 m
  have := mapDomain_weylAct_apply Ψ N
    (fun τ => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hf_inj τ))) b τ i
  simp only [Equiv.ofBijective_apply] at this
  rw [this, hf_rho]
end GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
