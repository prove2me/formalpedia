-- Prove2me | Theorems.hex_3f.hex_63.Thm_SharpQCap_eq_53
-- name    : SharpQCap.eq_53
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:30.604841+00:00
-- url     : https://prove2.me/theorems/3f63bf33-db9d-5c0c-a86e-2a8f3f479c88
-- title:
--   Eqs. (53)–(54) — $\Omega[\eta_1]\circ\Omega[\eta_2]=\Omega[\eta_1+\eta_2-\eta_1\eta_2]$ and $\Omega[\eta]=\Omega[2\eta-1]\circ\Omega[1/2]$
-- statement:
--   Let $d\ge3$. For all $\eta_1,\eta_2\in[0,1]$, $\Omega[\eta_1]\circ\Omega[\eta_2]=\Omega[\eta_1+\eta_2-\eta_1\eta_2]$, and for every $\eta\in[1/2,1]$, $\Omega[\eta]=\Omega[2\eta-1]\circ\Omega[1/2]$, as maps on all $d\times d$ matrices.
--
--   Differences from the source:
--   - reading: (53) printed without a parameter range → η₁, η₂ ∈ [0, 1]; reason: the range on which Ω[η] is defined (52); then η₁ + η₂ − η₁η₂ ∈ [0, 1]
--   - encoding: equality of channels → equality of the maps on every d × d matrix; reason: channels are linear maps; same statement
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Eqs. (53)–(54) (composition of Ω[η]), p. 9

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Eqs. (53)–(54), p. 9:
"Because the population remaining in `|1⟩` multiplies, `Ω[η₁] ∘ Ω[η₂] = Ω[η₁+η₂−η₁η₂]` (53), so
that for every `η ∈ [1/2, 1]`, `Ω[η] = Ω[2η−1] ∘ Ω[1/2]` (54)."

`Ω[η]` is defined for `η ∈ [0, 1]` (52), the range of (53); `d ≥ 3` is the standing assumption of
Sec. VII. Equality of channels is equality of maps on all `d × d` matrices.
-/

namespace SharpQCap

/-- **Eqs. (53)–(54)** (composition of multilevel amplitude-damping channels). -/
theorem eq_53 (d : ℕ) (hd : 3 ≤ d) :
    (∀ (η₁ η₂ : ℝ) (h₁0 : 0 ≤ η₁) (h₁1 : η₁ ≤ 1) (h₂0 : 0 ≤ η₂) (h₂1 : η₂ ≤ 1)
      (X : Matrix (Fin d) (Fin d) ℂ),
      (omega d η₁ h₁0 h₁1).apply ((omega d η₂ h₂0 h₂1).apply X) =
        (omega d (η₁ + η₂ - η₁ * η₂) (by nlinarith [mul_nonneg h₂0 (sub_nonneg.2 h₁1)])
          (by nlinarith [mul_nonneg (sub_nonneg.2 h₁1) (sub_nonneg.2 h₂1)])).apply X) ∧
    (∀ (η : ℝ) (h0 : 1 / 2 ≤ η) (h1 : η ≤ 1) (X : Matrix (Fin d) (Fin d) ℂ),
      (omega d η (by linarith) h1).apply X =
        (omega d (2 * η - 1) (by linarith) (by linarith)).apply
          ((omega d (1 / 2) (by norm_num) (by norm_num)).apply X)) := by sorry

end SharpQCap
