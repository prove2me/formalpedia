-- Prove2me | Theorems.hex_04.hex_19.Thm_Kyprianou_Ch03_levy_concat_inc_reindex
-- name    : Kyprianou.Ch03.levy_concat_inc_reindex
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:02:39.900245+00:00
-- url     : https://prove2.me/theorems/0419a81a-9813-418d-bdb1-1127fe336acc
-- title:
--   Reindex concatenated increment IndepFun to past vs future successive increments
-- statement:
--   After obtaining independence of the past and future index blocks of successive increments on a concatenated monotone grid straddling $\tau$, reindexing those blocks recovers independence between the successive past increments along $e$ and the successive post-$\tau$ lag increments.
--
--   **Formalization Note.** `IndepFun` reindexing after `iIndepFun.indepFun_finset`.
-- source:
--   Kyprianou Ch.3; HasIndependentIncrements packaging

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

namespace Kyprianou.Ch03

/-- After splitting the concatenated increment family via `indepFun_finset`,
reindexing the past/future blocks recovers the stated `IndepFun` of successive
past vs successive post-`τ` increments. -/
theorem levy_concat_inc_reindex
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (τ : NNReal)
    (k : ℕ) (e : Fin (k + 1) → NNReal) (helast : e (Fin.last k) = τ)
    (m : ℕ) (lags : Fin (m + 1) → NNReal) (h0 : lags 0 = 0)
    (hXmeas : ∀ t : NNReal, Measurable (X t))
    (hSplit :
      let n := k + m
      let times : Fin (n + 1) → NNReal := fun i =>
        if h : (i : ℕ) ≤ k then e ⟨i, Nat.lt_succ_of_le h⟩
        else τ + lags ⟨(i : ℕ) - k, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.lt_succ_iff.mp i.is_lt))⟩
      let S : Finset (Fin n) := Finset.univ.map (Fin.castAddEmb m : Fin k ↪ Fin n)
      let T : Finset (Fin n) := Finset.univ.map (Fin.natAddEmb k : Fin m ↪ Fin n)
      IndepFun
        (fun ω (i : S) => X (times i.1.succ) ω - X (times i.1.castSucc) ω)
        (fun ω (i : T) => X (times i.1.succ) ω - X (times i.1.castSucc) ω)
        P) :
    IndepFun
      (fun ω (j : Fin k) => X (e j.succ) ω - X (e j.castSucc) ω)
      (fun ω (i : Fin m) => X (τ + lags i.succ) ω - X (τ + lags i.castSucc) ω)
      P := by
  sorry

end Kyprianou.Ch03
