-- Prove2me | Theorems.hex_45.hex_c9.Thm_GlobalTheory_CoefficientContraction_eq_zero_of_contractions
-- name    : GlobalTheory.CoefficientContraction.eq_zero_of_contractions
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:20.572831+00:00
-- url     : https://prove2.me/theorems/45c9e645-14a5-4a2f-a75e-232b0c96f857
-- title:
--   Coefficient Contraction: eq zero of contractions
-- statement:
--   The Coefficient Contraction construction uses the eq zero of contractions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/EqZeroOfContractions.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/EqZeroOfContractions.lean#L15-L22

import Mathlib
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfContractions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CoefficientContraction

theorem GlobalTheory.CoefficientContraction.eq_zero_of_contractions {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (t : TensorProduct ℚ V W)
    (h : ∀ m : W →ₗ[ℚ] ℚ, TensorProduct.rid ℚ V (LinearMap.lTensor V m t) = 0) : t = 0 := by sorry
