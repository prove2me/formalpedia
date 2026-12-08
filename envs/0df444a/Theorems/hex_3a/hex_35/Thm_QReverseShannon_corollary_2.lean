-- Prove2me | Theorems.hex_3a.hex_35.Thm_QReverseShannon_corollary_2
-- name    : QReverseShannon.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:09.289372+00:00
-- url     : https://prove2.me/theorems/3a351ef5-12df-59b9-bd67-661ed26d8668
-- title:
--   Corollary 2 — classical resource equivalences (14)-(16)
-- statement:
--   For a discrete memoryless channel $\mathcal N$ on a nonempty input alphabet and an input law $p$: (14) $\langle\mathcal N_F:p\rangle\le I(X;Y)[c\to c]+H(Y|X)[cc]$ and $I(X;Y)[c\to c]+H(Y|X)[cc]\le\langle\mathcal N_F:p\rangle$. (15) Up to a finite rate of shared randomness added on the source side, $\langle\mathcal N_F:p\rangle$ and $\langle\mathcal N:p\rangle$ reduce to each other, and so do $\langle\mathcal N:p\rangle$ and $I(X;Y)[c\to c]$. (16) Up to a finite rate of shared randomness, $\langle\mathcal N_F\rangle$ and $\langle\mathcal N\rangle$ reduce to each other, and so do $\langle\mathcal N\rangle$ and $(\max_pI(X;Y))[c\to c]$.
--
--   Differences from the source:
--   - reading: '=' between resources → reducibility in both directions; reason: Sec. I-B, p. 3: α ≤ β and β ≤ α is a resource equivalence
--   - reading: X + ∞[cc] = Y + ∞[cc] → ∃ r ≥ 0, X + r[cc] ≥ Y, and ∃ r ≥ 0, Y + r[cc] ≥ X (no shared randomness required on the target side); reason: rbits on the target side can be passed through from an unlimited supply; the planned reading is 'for some finite rate r of shared randomness'
--   - reading: the chains A = B = C in (15), (16) → the two consecutive equivalences A = B and B = C; reason: A = C follows by transitivity of reducibility
--   - encoding: relative resource ⟨N_F : p⟩ as a source, 'accuracy guaranteed only on p^{⊗n}' → the protocol must work for every implementation of its ⌈(1+δ)n⌉ parallel channel uses that is η-accurate on p^{⊗m}, for some tolerance η > 0 that may depend on n (exact uses, guaranteed only on the support of p^{⊗m}); reason: formalizes the guarantee of the relative resource and 'n(1+δ) copies of α' (p. 3); for worst-case sources it is equivalent to exact use
--   - encoding: n(1+δ) copies of α → ⌈(1+δ)n c⌉ cbits, ⌈(1+δ)n r⌉ rbits, ⌈(1+δ)n⌉ channel uses; targets ⌈n·rate⌉ units; reason: rounding conventions that do not change asymptotic rates
--   - encoding: discrete memoryless channel → finite alphabets, nonempty input alphabet; reason: excludes only the empty alphabet
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Corollary 2, p. 7

import Definitions.hex_06.hex_64.Def_QReverseShannon_Classical

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Corollary 2, p. 7:
"`⟨N_F : p⟩ = I(X;Y)[c → c] + H(Y|X)[cc]` (14)
`⟨N_F : p⟩ + ∞[cc] = ⟨N : p⟩ + ∞[cc] = I(X;Y)[c → c] + ∞[cc]` (15)
`⟨N_F⟩ + ∞[cc] = ⟨N⟩ + ∞[cc] = (max_p I(X;Y))[c → c] + ∞[cc]` (16)".
Each `=` is reducibility in both directions; `α + ∞[cc] ≥ β + ∞[cc]` is read as: `α + r[cc] ≥ β`
for some finite rate `r ≥ 0` of shared randomness.
-/

namespace QReverseShannon

/-- **Corollary 2.** For a discrete memoryless channel `N` and an input law `p`: (14) both
directions; (15) and (16) as equivalences up to a finite rate of shared randomness on the source
side, between consecutive members of each chain. -/
theorem corollary_2 {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (N : X → Y → ℝ) (hN : IsStoch N) (p : X → ℝ) (hp : IsDist p) :
    -- (14)
    (CReduces (stdSrcC (mutXY p N) (condYX p N)) (chanFTgtC N (some p)) ∧
      CReduces (chanSrcC N true (some p) 0) (stdTgtC (mutXY p N) (condYX p N))) ∧
    -- (15): ⟨N_F : p⟩ + ∞[cc] = ⟨N : p⟩ + ∞[cc]
    ((∃ r : ℝ, 0 ≤ r ∧ CReduces (chanSrcC N true (some p) r) (chanTgtC N (some p))) ∧
      (∃ r : ℝ, 0 ≤ r ∧ CReduces (chanSrcC N false (some p) r) (chanFTgtC N (some p)))) ∧
    -- (15): ⟨N : p⟩ + ∞[cc] = I(X;Y)[c → c] + ∞[cc]
    ((∃ r : ℝ, 0 ≤ r ∧ CReduces (chanSrcC N false (some p) r) (stdTgtC (mutXY p N) 0)) ∧
      (∃ r : ℝ, 0 ≤ r ∧ CReduces (stdSrcC (mutXY p N) r) (chanTgtC N (some p)))) ∧
    -- (16): ⟨N_F⟩ + ∞[cc] = ⟨N⟩ + ∞[cc]
    ((∃ r : ℝ, 0 ≤ r ∧ CReduces (chanSrcC N true none r) (chanTgtC N none)) ∧
      (∃ r : ℝ, 0 ≤ r ∧ CReduces (chanSrcC N false none r) (chanFTgtC N none))) ∧
    -- (16): ⟨N⟩ + ∞[cc] = (max_p I(X;Y))[c → c] + ∞[cc]
    ((∃ r : ℝ, 0 ≤ r ∧ CReduces (chanSrcC N false none r) (stdTgtC (capC N) 0)) ∧
      (∃ r : ℝ, 0 ≤ r ∧ CReduces (stdSrcC (capC N) r) (chanTgtC N none))) := by sorry

end QReverseShannon
