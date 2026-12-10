-- Prove2me | solution 1 for BlumeMayle2026.theorem3
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:34:55.055034+00:00
-- url     : https://prove2.me/submissions/72f5778e-8d04-47f4-b182-2634968ea7e2

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Theorems.hex_39.hex_3a.Thm_BlumeMayle2026_prop11
import Theorems.hex_5b.hex_ed.Thm_BlumeMayle2026_lemma12
import Theorems.hex_38.hex_5d.Thm_BlumeMayle2026_lemma13
import Mathlib

open BlumeMayle2026

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution (n h : ℕ) (hh : 0 < h) (hn : IsProdThreeDistinctPrimes n)
    (hnh : IsProdThreeDistinctPrimes (n + h)) :
    (Jump n h ↔ ∃ p b c d e f : ℕ, 0 < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ d + e = b + c + f ∧
      d * e = b * c + b * f + c * f ∧ p.Prime ∧ (p + b).Prime ∧ (p + c).Prime ∧
      (p + d).Prime ∧ (p + e).Prime ∧ (p + f).Prime ∧ n = p * (p + d) * (p + e) ∧
      n + h = (p + b) * (p + c) * (p + f)) ∧
    (∀ p b c d e f : ℕ, d + e = b + c + f → d * e = b * c + b * f + c * f →
      n = p * (p + d) * (p + e) → n + h = (p + b) * (p + c) * (p + f) → h = b * c * f) ∧
    (Jump n h → 32 ∣ h ∧ 320 ≤ h) := by
  have P := prop11 n h hh hn hnh
  refine ⟨P.1, ?_, fun hj => ?_⟩
  · rintro p b c d e f h1 h2 rfl hnh'
    zify at h1 h2 hnh' ⊢
    linear_combination hnh' - p ^ 2 * h1 - p * h2
  · obtain ⟨p, b, c, d, e, f, h0, hbc, hcd, hde, hef, h1, h2, hp, hpb, hpc, hpd, hpe, hpf, hn',
      hnh'⟩ := P.1.1 hj
    obtain ⟨rfl, eb, ec, ed, ee, ef⟩ :=
      P.2 p b c d e f h0 hbc hcd hde hef h1 h2 hp hpb hpc hpd hpe hpf hn' hnh'
    have := lemma12 b c d e f (mod_cast eb) (mod_cast ec) (mod_cast ed) (mod_cast ee)
      (mod_cast ef) (mod_cast h1) (mod_cast h2)
    exact ⟨mod_cast this,
      (lemma13 b c d e f p eb ec ed ee ef h0 hbc hcd hde hef h1 h2 hp hpb hpc hpd hpe hpf).2.2⟩
