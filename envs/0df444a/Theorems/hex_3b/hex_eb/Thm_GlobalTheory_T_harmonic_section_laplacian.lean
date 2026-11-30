-- Prove2me | Theorems.hex_3b.hex_eb.Thm_GlobalTheory_T_harmonic_section_laplacian
-- name    : GlobalTheory.T.harmonic_section_laplacian
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:47:26.83628+00:00
-- url     : https://prove2.me/theorems/3beb895e-fb00-43e2-bfd9-230531897bea
-- title:
--   T: harmonic section laplacian
-- statement:
--   The T construction uses the harmonic section laplacian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicSectionLaplacianStatement.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicSectionLaplacianStatement.lean#L8-L15

import Mathlib
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicSectionLaplacian
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_f3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicSectionLaplacianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harmonic_section_laplacian : ∀ {g : ℕ} (G K : Matrix (Fin g) (Fin g) ℂ) (hKG : Kᵀ * G = 2)
    (ψ : (Fin g → ℂ) → ℂ) (hψ : ContDiff ℝ 2 ψ)
    (hdd : ∀ z a c, d10 (fun z' => d01 ψ z' (ev c)) z (ev a) = -(π : ℂ) * K a c)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : ContDiff ℝ 2 f) (hharm : ∀ z, fibreOp G ψ f z = 0)
    (z : Fin g → ℂ) (S : Finset (Fin (0 + 0 + g))),
    ∑ a, ∑ c, G a c * (d10 (fun z' => d01 (fun z'' => f z'' S) z' (ev c)) z (ev a) +
      d10 ψ z (ev a) * d01 (fun z'' => f z'' S) z (ev c)) = 2 * π * S.card * f z S := by sorry
