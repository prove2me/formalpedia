-- Prove2me | solution 2 for OAI.LipschitzCounterexample.CompactWSC.exists_small_dyadic_difference
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T22:25:50.490115+00:00
-- url     : https://prove2.me/submissions/f9ee3333-e276-48b5-b2e8-ddc8ec02aa21

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/HilbertBlocks.lean:L76-L93
-- (upload_full_project.md Phase 4): solution for node OAI.LipschitzCounterexample.CompactWSC.exists_small_dyadic_difference. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates
import Definitions.hex_fc.hex_18.Def_OAI_Analysis_LipschitzEquivalence_SlowAngles
import Definitions.hex_2f.hex_23.Def_OAI_Analysis_LipschitzEquivalence_RotatingStages
import Definitions.hex_a1.hex_b6.Def_OAI_Analysis_LipschitzEquivalence_HilbertBijection
import Definitions.hex_1c.hex_3d.Def_OAI_Analysis_LipschitzEquivalence_LocalOrthogonality
import Definitions.hex_f9.hex_5c.Def_OAI_Analysis_LipschitzEquivalence_SeparableCoordinates
import Definitions.hex_cc.hex_7f.Def_OAI_Analysis_LipschitzEquivalence_LocalLipschitz
import Definitions.hex_c7.hex_18.Def_OAI_Analysis_LipschitzEquivalence_CompactLipschitz
import Definitions.hex_3d.hex_7d.Def_OAI_Analysis_LipschitzEquivalence_CompactLocalization
import Definitions.hex_28.hex_5a.Def_OAI_Analysis_LipschitzEquivalence_CompleteContinuity
import Definitions.hex_84.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_SupportedDuality
import Definitions.hex_c3.hex_17.Def_OAI_Analysis_LipschitzEquivalence_Multipliers
import Definitions.hex_01.hex_95.Def_OAI_Analysis_LipschitzEquivalence_FiniteReduction
import Definitions.hex_35.hex_37.Def_OAI_Analysis_LipschitzEquivalence_FiniteMultipliers
import Definitions.hex_6d.hex_45.Def_OAI_Analysis_LipschitzEquivalence_CompactSupports
import Definitions.hex_95.hex_54.Def_OAI_Analysis_LipschitzEquivalence_CompactReduction
import Definitions.hex_70.hex_16.Def_OAI_Analysis_LipschitzEquivalence_CauchyReduction
import Definitions.hex_8f.hex_c1.Def_OAI_Analysis_LipschitzEquivalence_HilbertBlocks

-- ---- from OAI.Analysis.LipschitzEquivalence.HilbertBlocks ----
namespace OAI

universe uE uF uH

noncomputable section
namespace LipschitzCounterexample.CompactWSC
open scoped BigOperators

variable {E : Type uE} [AddCommGroup E] [Module ℝ E]

variable {F : Type uF} [AddCommGroup F] [Module ℝ F]

theorem dyadic_energy_bound (Q : E → ℝ)
    (hmid : ∀ x y, Q ((1/2 : ℝ) • (x+y)) = (Q x+Q y)/2-Q (x-y)/4)
    (u : ℕ → E) (N : ℕ) (C ε : ℝ)
    (hu : ∀ k < N, Q (u k) ≤ C)
    (hgap : ∀ n k, k+2^(n+1) ≤ N →
      ε ≤ Q (dyadicMean u n k-dyadicMean u n (k+2^n)))
    (n k : ℕ) (hk : k+2^n ≤ N) :
    Q (dyadicMean u n k) ≤ C-(n : ℝ)*ε/4 := by
  induction n generalizing k with
  | zero => simpa using hu k (by simpa using hk)
  | succ n ih =>
    have hpow : (2 : ℕ)^(n+1) = 2^n+2^n := by omega
    have hp : 0 < (2 : ℕ)^n := pow_pos (by norm_num) n
    have h₁ := ih k (by omega)
    have h₂ := ih (k+2^n) (by omega)
    have hg := hgap n k hk
    rw [dyadicMean_succ, hmid]
    push_cast
    linarith

theorem exists_small_dyadic_difference (Q : E → ℝ) (hQ : ∀ x, 0 ≤ Q x)
    (hmid : ∀ x y, Q ((1/2 : ℝ) • (x+y)) = (Q x+Q y)/2-Q (x-y)/4)
    (u : ℕ → E) {C ε : ℝ} (_hε : 0 < ε) (d : ℕ) (hd : 4*C < (d : ℝ)*ε)
    (hu : ∀ k < 2^d, Q (u k) ≤ C) :
    ∃ n k, n < d ∧ k+2^(n+1) ≤ 2^d ∧
      Q (dyadicMean u n k-dyadicMean u n (k+2^n)) < ε := by
  by_contra! h
  have hgap : ∀ n k, k+2^(n+1) ≤ 2^d →
      ε ≤ Q (dyadicMean u n k-dyadicMean u n (k+2^n)) := by
    intro n k hk
    have hn : n < d := by
      have hp : 2^(n+1) ≤ 2^d := by omega
      have : n+1 ≤ d := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hp
      omega
    exact h n k hn hk
  have hb := dyadic_energy_bound Q hmid u (2^d) C ε hu hgap d 0 (by simp)
  have hnonneg := hQ (dyadicMean u d 0)
  linarith

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

end LipschitzCounterexample.CompactWSC
end

end OAI

-- ---- platform node ----
open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.CompactWSC
open scoped BigOperators


theorem solution.{uE} : type_of% @_root_.OAI.LipschitzCounterexample.CompactWSC.exists_small_dyadic_difference.{uE} := @_root_.OAI.LipschitzCounterexample.CompactWSC.exists_small_dyadic_difference.{uE}
