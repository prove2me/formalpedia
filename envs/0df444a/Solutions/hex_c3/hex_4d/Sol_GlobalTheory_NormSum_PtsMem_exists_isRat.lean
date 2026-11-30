-- Prove2me | solution 1 for GlobalTheory.NormSum.PtsMem.exists_isRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:54:09.316364+00:00
-- url     : https://prove2.me/submissions/613c8d93-84d1-4ab6-b6b0-c90b5e416eb1

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.PtsMem
namespace GlobalTheory.NormSum.PtsMem
theorem _root_.solution (D : D7) {N : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E)
    (h : γ * (γ.map D.host.conj).transpose = 1) :
    ∃ g : GA D N, IsRat D (g : GL (Fin N) (AE D)) γ := by
  have h' : (γ.map D.host.conj).transpose * γ = 1 := mul_eq_one_comm.1 h
  have a : γ.map (inc D) * ((γ.map D.host.conj).transpose).map (inc D) = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  have b : ((γ.map D.host.conj).transpose).map (inc D) * γ.map (inc D) = 1 := by
    rw [← Matrix.map_mul, h', Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨⟨_, _, a, b⟩, (mem_GA D _).2 ?_⟩, rfl⟩
  change ((γ.map (inc D)).map (sgA D)).transpose * γ.map (inc D) = 1
  rw [← map_ct, b]
end GlobalTheory.NormSum.PtsMem
