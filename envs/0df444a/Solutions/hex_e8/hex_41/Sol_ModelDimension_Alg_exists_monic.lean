-- Prove2me | solution 1 for ModelDimension.Alg.exists_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:45:54.408867+00:00
-- url     : https://prove2.me/submissions/05ba1284-e436-4d96-a503-5e9e28baef75

import Mathlib
import Definitions.hex_dd.hex_71.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsRootAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open ModelDimension ModelDimension.Alg
namespace ModelDimension.Alg
theorem _root_.solution {V : Type} [CommRing V] (N : ℕ) [Finite (V ⧸ Ideal.span {(N : V)})] :
    ∃ m : ℕ, ∀ (α : V) (k : ℕ), ∃ P : ℤ[X], P.Monic ∧ P.natDegree = m ∧ (N : V) ^ k ∣ aeval α P := by
  classical
  let s : Set V := Set.range (Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {(N : V)})))
  have hs : s.Finite := Set.finite_range _
  have hsp : ∀ (k : ℕ) (x : V), ∃ y ∈ Submodule.span ℤ s, (N : V) ^ k ∣ x - y := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0, Submodule.zero_mem _, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy, z, hz⟩ := ih x
      let w := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {(N : V)})) (Ideal.Quotient.mk _ z)
      have hw : Ideal.Quotient.mk (Ideal.span {(N : V)}) w = Ideal.Quotient.mk _ z := Function.surjInv_eq _ _
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hw.symm)
      refine ⟨y + ((N : ℤ) ^ k) • w, Submodule.add_mem _ hy
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)), u, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      linear_combination hz + (N : V) ^ k * hu
  refine ⟨s.ncard, fun α k => ?_⟩
  let J : Ideal V := Ideal.span {(N : V) ^ k}
  have htop : Submodule.span ℤ (Ideal.Quotient.mk J '' s) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy, hd⟩ := hsp k x
    have : Ideal.Quotient.mk J x = Ideal.Quotient.mk J y := Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hd)
    rw [this]
    have := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ ℤ J).toLinearMap) hy
    rwa [Submodule.map_span] at this
  haveI : Module.Finite ℤ (V ⧸ J) := ⟨htop ▸ Submodule.fg_span (hs.image _)⟩
  obtain ⟨p, hp, hdeg, h0⟩ := LinearMap.exists_monic_and_natDegree_eq_and_aeval_eq_zero ℤ
    (Algebra.lmul ℤ (V ⧸ J) (Ideal.Quotient.mk J α))
  have hle : p.natDegree ≤ s.ncard := by
    rw [hdeg, ← htop]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (hs.image _)).trans (Set.ncard_image_le hs)
  have h1 : aeval (Ideal.Quotient.mk J α) p = 0 := by
    rw [aeval_algHom_apply] at h0
    exact Algebra.lmul_injective (h0.trans (map_zero _).symm)
  have h2 : (N : V) ^ k ∣ aeval α p := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ J) α p).symm.trans h1
  refine ⟨p * X ^ (s.ncard - p.natDegree), hp.mul (monic_X_pow _), ?_, ?_⟩
  · rw [hp.natDegree_mul (monic_X_pow _), natDegree_X_pow]; omega
  · rw [map_mul]; exact h2.mul_right _
end ModelDimension.Alg
