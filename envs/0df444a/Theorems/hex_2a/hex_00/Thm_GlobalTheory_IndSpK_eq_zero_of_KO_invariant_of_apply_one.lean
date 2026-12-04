-- Prove2me | Theorems.hex_2a.hex_00.Thm_GlobalTheory_IndSpK_eq_zero_of_KO_invariant_of_apply_one
-- name    : GlobalTheory.IndSpK.eq_zero_of_KO_invariant_of_apply_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:43:36.385061+00:00
-- url     : https://prove2.me/theorems/2a007cc3-491a-5660-b234-eba28e9da06e
-- title:
--   Ind Sp K: eq zero of KO invariant of apply one
-- statement:
--   The Ind Sp K construction uses the eq zero of KO invariant of apply one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedSphericalVanishingAtIdentity.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedSphericalVanishingAtIdentity.lean#L10-L39

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_d9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaStdMaxParab
import Definitions.hex_b1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSphericalVanishingAtIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.IndSpK

theorem GlobalTheory.IndSpK.eq_zero_of_KO_invariant_of_apply_one : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (a a' : ℕ) (α β : kˣ →* ℂˣ), ∀ f ∈ indSp a a' α β,
    (∀ u ∈ KO k (Fin (a + a')), ∀ h, f (h * u) = f h) → f 1 = 0 → f = 0 := by sorry
