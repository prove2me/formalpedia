-- Prove2me | Theorems.hex_15.hex_fb.Thm_BoundInfo_lemma_H_1
-- name    : BoundInfo.lemma_H_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:25.022311+00:00
-- url     : https://prove2.me/theorems/15fb0327-0943-5677-a75e-a5501a41f49c
-- title:
--   Lemma H.1: a deterministic channel that is less noisy than $P_{J|T}$ degrades to $J$
-- statement:
--   Let $Z=f(T)$ be a deterministic function of $T$ (finite alphabets) and $P_{J|T}$ a channel. If $P_{Z|T}\succeq_{\rm ln}P_{J|T}$, then $J$ is a stochastic degradation of $Z$: there is a channel $\rho:Z\to J$ with $P_{J|T=t}=\rho(f(t))$ for every $t$.
--
--   Differences from the source:
--   - encoding: J a random variable on a finite alphabet → [Nonempty J]; reason: excludes only the empty output alphabet, which carries no random variable; there, with T empty, no channel Z → J exists although the hypotheses hold vacuously
--   - encoding: less-noisy order: every finite U (Definition B.1) → LessNoisy quantifies over U = Fin k for every k ∈ ℕ; reason: every finite alphabet is some Fin k up to relabelling
--   - encoding: random variables and channels of the paper → laws and stochastic matrices as real functions on finite types with IsLaw / IsChannel hypotheses; reason: Lean representation; same objects
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Lemma H.1, p. 14

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Lemma H.1 (Deterministic less-noisy channels), arXiv:2607.25838v2, p. 14: let `Z = f(T)` be
deterministic; if `P_{Z|T} ⪰ln P_{J|T}`, then `J` is a stochastic degradation of `Z`: there is a
channel `ρ : Z → J` with `P_{J|T=t} = ρ(f(t))` for every `t`. -/
theorem lemma_H_1 {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J] [Nonempty J]
    (f : T → Z) (WJ : T → J → ℝ) (hJ : IsChannel WJ) (h : LessNoisy (detChannel f) WJ) :
    ∃ ρ : Z → J → ℝ, IsChannel ρ ∧ ∀ t, WJ t = ρ (f t) := by sorry

end BoundInfo
