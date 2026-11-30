-- Prove2me | Theorems.hex_13.hex_f3.Thm_GlobalTheory_T_scaledKoszulTestFamily_hasDerivAt_scale
-- name    : GlobalTheory.T.scaledKoszulTestFamily_hasDerivAt_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:27:57.733322+00:00
-- url     : https://prove2.me/theorems/13f30896-fc8f-5ef8-a24a-4a2c37ac0450
-- title:
--   T: scaled Koszul Test Family has Deriv At scale
-- statement:
--   The T construction uses the scaled Koszul Test Family has Deriv At scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledKoszulTestFamilyHasDerivAtScaleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledKoszulTestFamilyHasDerivAtScaleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledKoszulTestFamilyHasDerivAtScale
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledKoszulTestFamilyHasDerivAtScaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.scaledKoszulTestFamily_hasDerivAt_scale : ∀ {n : ℕ} (ε : Fin n → Bool) (G : ℝ → ℝ) (p : ℕ → GlobalTheory.PsCo.Pc1.Poly n) (q : GlobalTheory.PsCo.Pc1.Mode ε → ℕ → GlobalTheory.PsCo.Pc1.Poly n), ContDiff ℝ (⊤ : ℕ∞) G → GlobalTheory.PsCo.Pc1.IsKoszul ε p q → ∀ t : ℝ, 0 < t → ∀ g : GlobalTheory.PsCo.Pc1.Mat n, HasDerivAt (fun s : ℝ => GlobalTheory.PsCo.Pc1.famF ε G p s g) (((t⁻¹ : ℝ) : ℂ) * ∑ x : GlobalTheory.PsCo.Pc1.Mode ε, ∑ j ∈ Finset.range (GlobalTheory.PsCo.Pc1.nMode ε + 1), GlobalTheory.PsCo.Pc1.adBas ε (Matrix.single x.1.2 x.1.1 1) (iteratedDeriv (j + 1) (fun y => G (t * y))) (q x j) g) t := by sorry
