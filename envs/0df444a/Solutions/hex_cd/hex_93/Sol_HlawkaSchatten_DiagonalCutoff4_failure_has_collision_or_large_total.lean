-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.failure_has_collision_or_large_total
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T19:52:04.867521+00:00
-- url     : https://prove2.me/submissions/a8457761-95b2-4d83-87c3-6f416bad8898

import Definitions.hex_24.hex_8a.Def_HlawkaPeakSquareUniform
import Definitions.hex_4f.hex_ac.Def_Hlawka300BridgeLeadingSplit

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.MiddlePrimal

theorem solution {p : ℝ} (lo : Real.log 3 / Real.log (3/2) < p)
    (hi : p ≤ 29/10)
    (fail : ¬ HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p)) :
    ∃ (κ : ℝ) (P : PairSignMatrix) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool),
      GlobalPairFailure p (cyclicConstant p) κ P ∧
      OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s ∧
      ((∃ i k : Fin 3, i ≠ k ∧ o i 0 = o k 0) ∨
       8/17 * (∑ i, lpNorm p (pairOrbitRow P i)) < lpNorm p (pairOrbitTotal P)) := by
  have hp : 1 < p := by
    apply lt_trans _ lo
    have pos : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
    rw [lt_div_iff₀ pos,one_mul]
    exact Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  by_contra none
  apply fail
  apply HlawkaSchatten.MiddlePrimal.real_three_leading_split hp lo
  · intro κ P o s state chart i k ne eq
    exact none ⟨κ,P,o,s,state,chart,Or.inl ⟨i,k,ne,eq⟩⟩
  · intro κ P o s state chart bij
    apply HlawkaSchatten.MiddlePrimal.BridgeCone.Peak.exclude_uniform lo.le hi state.negative chart bij
    exact le_of_not_gt fun big => none ⟨κ,P,o,s,state,chart,Or.inr big⟩

#print axioms solution
