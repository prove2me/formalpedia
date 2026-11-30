-- Prove2me | Theorems.hex_26.hex_63.Thm_GlobalTheory_SqrtUnif_fractionRing_frobenius_algebraMap
-- name    : GlobalTheory.SqrtUnif.fractionRing_frobenius_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:07:06.872291+00:00
-- url     : https://prove2.me/theorems/26630793-f436-401d-83f9-8d634d6eea86
-- title:
--   Sqrt Unif: fraction Ring frobenius algebra Map
-- statement:
--   The Sqrt Unif construction uses the fraction Ring frobenius algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FractionRingFrobeniusAlgebraMap.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FractionRingFrobeniusAlgebraMap.lean#L25-L28

import Mathlib
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing QuadraticAlgebra
open GlobalTheory GlobalTheory.SqrtUnif
variable (p : ℕ) [hp : Fact p.Prime]

theorem GlobalTheory.SqrtUnif.fractionRing_frobenius_algebraMap {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (x : WittVector p k) : WittVector.FractionRing.frobenius p k (algebraMap _ _ x) =
      algebraMap _ (FractionRing (WittVector p k)) (WittVector.frobenius x) := by sorry
