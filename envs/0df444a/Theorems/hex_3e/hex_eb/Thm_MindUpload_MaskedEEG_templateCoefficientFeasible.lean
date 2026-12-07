-- Prove2me | Theorems.hex_3e.hex_eb.Thm_MindUpload_MaskedEEG_templateCoefficientFeasible
-- name    : MindUpload.MaskedEEG.templateCoefficientFeasible
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T22:58:54.128765+00:00
-- url     : https://prove2.me/theorems/3eeb30ef-4f1c-534c-a770-5e1b6ef4e727
-- title:
--   Exact coefficient intervals for two square-wave templates with missing EEG samples
-- statement:
--   HumanFlux's public synthetic EEG exercise uses coefficients of 10 Hz and 5 Hz square-wave templates and explicitly records the reference and units. Consider a different, idealized stress test: already normalized observations have an unknown constant offset $c$, a target square-wave coefficient $a$ and a second square-wave coefficient $b$. For a pair of known template signs $(s,t)\in\{-1,1\}^2$, the noiseless level is $c+s a+t b$. Each observed sign pair imposes a real interval $[L_{st},U_{st}]$ on that level, obtained, for example, by intersecting bounded-error reports from retained samples with those signs. A sign pair with no retained samples imposes no constraint; an observed sign pair with an inverted interval is inconsistent.
--
--   Prove that a candidate $a$ is feasible for some $c,b$ precisely when every observed interval is nonempty and, for each $t$ for which both $(+1,t)$ and $(-1,t)$ are observed,
--   $$
--    L_{+1,t}-U_{-1,t}\le 2a\le U_{+1,t}-L_{-1,t}.
--   $$
--   In particular, conditional on consistent data, a missing within-stratum sign contrast imposes no bound on $a$ from that stratum. These exact bounds can diagnose a coefficient made unrecoverable by artifact masking, without assuming that missing samples are zeros or trusting the unmasked correlation formula.
--
--   This is a mathematical stress test for two-valued templates and a constant nuisance offset, not a theorem about reference transformations of measured EEG or about band power. The Lean statement uses false for sign $-1$ and true for sign $+1$.
-- source:
--   https://mind-upload.com/projects/resources/

import Mathlib.Data.Real.Basic

namespace MindUpload.MaskedEEG

theorem templateCoefficientFeasible
    (lo hi : Bool → Bool → ℝ) (seen : Bool → Bool → Bool) (a : ℝ) :
    (∃ c b : ℝ, ∀ s t : Bool, seen s t = true →
      lo s t ≤ c + (if s then a else -a) + (if t then b else -b) ∧
      c + (if s then a else -a) + (if t then b else -b) ≤ hi s t) ↔
    (∀ s t : Bool, seen s t = true → lo s t ≤ hi s t) ∧
    (∀ t : Bool, seen true t = true → seen false t = true →
      lo true t - hi false t ≤ 2 * a ∧ 2 * a ≤ hi true t - lo false t) := by sorry

end MindUpload.MaskedEEG
