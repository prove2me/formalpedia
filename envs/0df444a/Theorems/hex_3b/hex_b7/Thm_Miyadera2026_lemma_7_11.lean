-- Prove2me | Theorems.hex_3b.hex_b7.Thm_Miyadera2026_lemma_7_11
-- name    : Miyadera2026.lemma_7_11
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:48:27.916892+00:00
-- url     : https://prove2.me/theorems/3bb71ffd-a231-5985-a196-28356a5e304c
-- title:
--   Lemma 7.11 (corrected): asymptotics of W
-- statement:
--   For $M\ge1$: $\big|W_L(L+M+1)/(2\varphi^{L+M})-A(L)\big|\le3\varphi^{-M}$; and for $L_1\le L$: $A(L)\ge\frac15-\frac{\varphi^{-2L_1}}5-\frac{\varphi^3}{2\sqrt5}\varphi^{-L_1}$. The paper states the first bound for $|W|$, which fails at $L=2$; the signed version is what its proof establishes.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Lemma 7.11 (corrected)

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem lemma_7_11 :
    (∀ L M : ℕ, 1 ≤ M →
      |(W (L + M + 1) ⟨L, by omega⟩ : ℝ) / (2 * phi ^ (L + M)) - Acoef L| ≤ 3 * phi⁻¹ ^ M) ∧
    ∀ L L₁ : ℕ, L₁ ≤ L →
      1 / 5 - phi⁻¹ ^ (2 * L₁) / 5 - phi ^ 3 / (2 * Real.sqrt 5) * phi⁻¹ ^ L₁ ≤ Acoef L := by sorry

end Miyadera2026
