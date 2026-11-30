-- Prove2me | Theorems.hex_1f.hex_47.Thm_BaseChangeColon_subst_abs
-- name    : BaseChangeColon.subst_abs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:22:58.313684+00:00
-- url     : https://prove2.me/theorems/1f4757fb-1e25-4374-a86b-e3eae03b3a71
-- title:
--   Base Change Colon: subst abs
-- statement:
--   The Base Change Colon construction uses the subst abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L114-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L114-L130

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}

theorem BaseChangeColon.subst_abs [AddCommGroup G] [Fintype σ] (d : ℕ) (n : List G → ℝ)
    (hp : ∀ l l', l.Perm l' → n l = n l')
    (ha : ∀ b b' l, l.length + 1 = d → n ((b + b') :: l) = n (b :: l) + n (b' :: l))
    (cls : σ → G) (M : σ' → σ → ℤ) (H : MvPolynomial σ' ℝ) (m : ℕ) (hH : H.IsHomogeneous m)
    (Q : List G) (hQ : m + Q.length = d) :
    (∑ μ ∈ H.support, H.coeff μ * n ((μ.toMultiset.map fun t => ∑ i, M t i • cls i).toList ++ Q)) =
      evL (fun μ => n ((μ.toMultiset.map cls).toList ++ Q))
        (aeval (fun t => ∑ i, (C (M t i : ℝ) * X i : MvPolynomial σ ℝ)) H) := by sorry
