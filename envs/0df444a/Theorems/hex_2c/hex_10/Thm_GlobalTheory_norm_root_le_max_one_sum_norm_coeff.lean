-- Prove2me | Theorems.hex_2c.hex_10.Thm_GlobalTheory_norm_root_le_max_one_sum_norm_coeff
-- name    : GlobalTheory.norm_root_le_max_one_sum_norm_coeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:46:03.41944+00:00
-- url     : https://prove2.me/theorems/2c105ac7-59d9-4126-9341-593ef9beb031
-- title:
--   Global Theory: norm root le max one sum norm coeff
-- statement:
--   The Global Theory construction uses the norm root le max one sum norm coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootLeMaxOneSumNormCoeff.lean#L17-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootLeMaxOneSumNormCoeff.lean#L17-L50

import Mathlib
import Definitions.hex_2d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootLeMaxOneSumNormCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.norm_root_le_max_one_sum_norm_coeff :
    ∀ {A K : Type} [CommRing A] [NormedField K] (ψ : A →+* K) {d : ℕ} (ζ : Fin d → K), (∀ j, ‖ζ j‖ ≤ 1) →
    ∀ (p : Polynomial (MvPolynomial (Fin d) A)), p.Monic → ∀ (α : K),
      p.eval₂ (MvPolynomial.eval₂Hom ψ ζ) α = 0 →
      ‖α‖ ≤ max 1 (∑ l ∈ Finset.range p.natDegree, ∑ s ∈ (p.coeff l).support, ‖ψ ((p.coeff l).coeff s)‖) := by sorry
