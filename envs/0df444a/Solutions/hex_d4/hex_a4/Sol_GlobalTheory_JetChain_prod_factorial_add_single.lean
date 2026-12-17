-- Prove2me | solution 1 for GlobalTheory.JetChain.prod_factorial_add_single
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:35:35.598033+00:00
-- url     : https://prove2.me/submissions/bcc686a4-8281-4d82-a9bb-130e8accd1e4

import Mathlib
set_option maxHeartbeats 400000

open NumberField IsDedekindDomain Matrix
open Classical
noncomputable section
variable {σ K : Type} [CommRing K]

theorem solution [Fintype σ] [DecidableEq σ] (α : σ →₀ ℕ) (j : σ) :
    ((α + Finsupp.single j 1).prod fun _ n => (n.factorial : K)) =
      (α.prod fun _ n => (n.factorial : K)) * ((α j : K) + 1) := by
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => ((α i).factorial : K)) (Finset.mem_univ j)]
  have : ∏ i ∈ Finset.univ.erase j, ((((α + Finsupp.single j 1 : σ →₀ ℕ)) i).factorial : K)
      = ∏ i ∈ Finset.univ.erase j, ((α i).factorial : K) :=
    Finset.prod_congr rfl (fun i hi => by
      simp [Finsupp.single_apply, Ne.symm (Finset.ne_of_mem_erase hi)])
  rw [this]
  simp [Finsupp.single_apply, Nat.factorial_succ]
  ring

