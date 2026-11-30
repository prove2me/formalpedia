-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.sample_local
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:11.223229+00:00
-- url     : https://prove2.me/submissions/3126b222-2894-417c-bc61-36040c3bd2e5

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_7e.hex_b0.Thm_OnlineRealSampling_Exact_Aux_machine_run_local

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

theorem solution (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) (ω ω' : ℕ → Bool) (out : SampleOut)
    (h : sampleRun w O Z M Δ ω = some out) (hω : ∀ j, j < out.T → ω' j = ω j) :
    sampleRun w O Z M Δ ω' = some out := by
  unfold sampleRun at h ⊢
  rcases h1 : (intervalSample w).run O w ω (ISState.init Z M) with _ | c1
  · rw [h1] at h; exact absurd h (by simp)
  rw [h1] at h
  rcases h2 : (recycle w).run O w (fun j => ω (c1.pos + j))
      (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs) with _ | c2
  · simp only [h2] at h; exact absurd h (by simp)
  simp only [h2, Option.some.injEq] at h
  subst h
  have e1 : (intervalSample w).run O w ω' (ISState.init Z M) = some c1 :=
    Aux.machine_run_local _ _ _ _ _ _ _ h1 (fun j hj => hω j (by dsimp only; omega))
  rw [e1]
  have e2 : (recycle w).run O w (fun j => ω' (c1.pos + j))
      (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs) = some c2 :=
    Aux.machine_run_local _ _ _ _ _ _ _ h2 (fun j hj => hω _ (by dsimp only; omega))
  simp only [e2]
