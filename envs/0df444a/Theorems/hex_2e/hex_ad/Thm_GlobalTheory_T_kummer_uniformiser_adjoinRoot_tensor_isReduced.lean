-- Prove2me | Theorems.hex_2e.hex_ad.Thm_GlobalTheory_T_kummer_uniformiser_adjoinRoot_tensor_isReduced
-- name    : GlobalTheory.T.kummer_uniformiser_adjoinRoot_tensor_isReduced
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:02:13.462572+00:00
-- url     : https://prove2.me/theorems/2eadf529-505d-468e-8f85-e0d7d37e69bf
-- title:
--   T: kummer uniformiser adjoin Root tensor is Reduced
-- statement:
--   The T construction uses the kummer uniformiser adjoin Root tensor is Reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerUniformiserAdjoinRootTensorIsReducedStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerUniformiserAdjoinRootTensorIsReducedStatement.lean#L8-L13

import Mathlib
import Definitions.hex_5c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerUniformiserAdjoinRootTensorIsReduced
import Mathlib
import Definitions.hex_a2.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerUniformiserAdjoinRootTensorIsReducedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kummer_uniformiser_adjoinRoot_tensor_isReduced : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D],
    Nonempty (D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π)) → Irreducible π → IsUnit (e : S) →
    IsReduced (TensorProduct S D L) := by sorry
