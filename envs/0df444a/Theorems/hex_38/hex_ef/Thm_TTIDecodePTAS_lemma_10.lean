-- Prove2me | Theorems.hex_38.hex_ef.Thm_TTIDecodePTAS_lemma_10
-- name    : TTIDecodePTAS.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:41.98002+00:00
-- url     : https://prove2.me/theorems/38efd283-0531-5e3a-b43c-dfc0a7981c1c
-- title:
--   Lemma 10 — clearing excitations next to the lines costs at most a $(1+\varepsilon)$ factor for half the offsets $(c,d)$
-- statement:
--   Let $C$ be a 2D TTI code in which every qubit is in the support of at most $w$ stabilizer generators. Let $0<\varepsilon<1$ and $s_0\ge192qw/\varepsilon$, and let $L=s_0 2^{i_0}$. Then for every valid syndrome $\sigma$, for at least half of the offsets $(c,d)\in[0,s_0)^2$ there is an operator $e'$ with syndrome $\sigma'$ such that
--
--   1. $\tilde\sigma:=\sigma+\sigma'$ has no excitations on plaquettes adjacent to the boundary of any shifted square (any plaquette with a corner on a line $x\equiv c$ or $y\equiv d \pmod{s_0}$), and
--   2. for **every** $(1+\varepsilon/4)$-approximation $\tilde e_\varepsilon$ to the minimum-weight error for $\tilde\sigma$, the error $\tilde e_\varepsilon+e'$ is a $(1+\varepsilon)$-approximation to the minimum-weight error for $\sigma$.
--
--   This reduces the general 2D TTI case to syndromes for which the Patching and Rerouting Properties can be proved (Lemmas 11 and 12).
--
--   Differences from the source:
--   - reading: "2D TTI code" → IsTwoDimTTI (commuting generators for large L, topological order, the Sec. II string-operator structure as an explicit predicate); reason: the paper's normal form and the string-operator facts it imports from [Yos11, Haa13, Bom14] (pp. 3–5), which its proof uses to move excitations at cost C = 6q
--   - reading: "plaquettes adjacent to the boundary of any shifted square" → plaquettes with a corner on a line x ≡ c or y ≡ d (mod s₀); reason: every line bounds level-i₀ squares when i₀ ≥ 1 (p. 5); for i₀ = 0 the Lean condition is the stronger one
--   - generalization: s₀ a power of two → any natural s₀ ≥ 192qw/ε; reason: the printed case is an instance
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Lemma 10, p. 15 (PDF 15)

import Mathlib
import Definitions.hex_7c.hex_c0.Def_TTIDecodePTAS_Dissection

namespace TTIDecodePTAS

open Finset

open Classical in
/-- **Lemma 10** (p. 15). Let `C` be a 2D TTI code in which every qubit is in the support of at most
`w` generators, `0 < ε < 1` and `s₀ ≥ 192qw/ε`. For every `L = s₀ 2^{i₀}` and every valid syndrome
`σ`, for at least half of the offsets `(c, d) ∈ [0, s₀)²` there is an operator `e′` such that
`σ̃ = σ + syndrome(e′)` has no excitation on a plaquette adjacent to a line, and for every
`(1 + ε/4)`-approximation `ẽ_ε` for `σ̃`, `ẽ_ε + e′` is a `(1 + ε)`-approximation for `σ`. -/
theorem lemma_10 (C : TTICode) (hC : IsTwoDimTTI C) (w : ℕ) (hw : IsWBounded C w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (s0 : ℕ) (hs0 : 192 * (C.q : ℝ) * w / ε ≤ s0)
    (i0 L : ℕ) [NeZero L] (hL : L = s0 * 2 ^ i0)
    (σ : Gen C L → ZMod 2) (hσ : ∃ e : Err L C.q, syndrome C e = σ) :
    s0 ^ 2 ≤ 2 * ((range s0 ×ˢ range s0).filter (fun cd : ℕ × ℕ =>
      ∃ e' : Err L C.q, ClearOfLines C s0 cd.1 cd.2 (σ + syndrome C e') ∧
        ∀ et : Err L C.q, IsApprox C (σ + syndrome C e') (ε / 4) et →
          IsApprox C σ ε (et + e'))).card := by sorry

end TTIDecodePTAS
