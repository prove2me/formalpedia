-- Prove2me | solution 1 for SurrealSumMission_interpolant_sum_op
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-01T20:34:01.505337+00:00
-- url     : https://prove2.me/submissions/b0daa939-9351-44e9-b498-a3dfb2466131

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem solution
    (R : (ℕ → F) → SurrealSumMission_GeneticFunction F)
    (hR : ∀ f : ℕ → F, SurrealSumMission_IsCanonicalInterpolant F (R f) f)
    (hadd : ∀ f g : ℕ → F, SurrealSumMission_PreGF.eval (R (fun n => f n + g n)) ![SurrealSumMission_omega F] =
      SurrealSumMission_PreGF.eval (R f) ![SurrealSumMission_omega F] + SurrealSumMission_PreGF.eval (R g) ![SurrealSumMission_omega F])
    (hscale : ∀ (c : F) (f : ℕ → F),
      SurrealSumMission_PreGF.eval (R (fun n => c * f n)) ![SurrealSumMission_omega F] =
        c * SurrealSumMission_PreGF.eval (R f) ![SurrealSumMission_omega F])
    (hsingle : ∀ k : ℕ,
      SurrealSumMission_PreGF.eval (R (fun n => if n = k then (1 : F) else 0)) ![SurrealSumMission_omega F] = 1) :
    Nonempty (SurrealSumMission_SumOp F) := by
  refine ⟨SurrealSumMission_SumOp.mk
    (fun f => SurrealSumMission_PreGF.eval (R f) ![SurrealSumMission_omega F]) ?_ ?_ ?_ ?_⟩
  · intro f g
    exact hadd f g
  · intro f g h
    have hfg : f = g := funext h
    rw [hfg]
  · intro k
    exact hsingle k
  · intro c f
    exact hscale c f

