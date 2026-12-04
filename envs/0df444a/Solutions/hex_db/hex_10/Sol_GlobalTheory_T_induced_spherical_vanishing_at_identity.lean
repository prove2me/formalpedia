-- Prove2me | solution 1 for GlobalTheory.T.induced_spherical_vanishing_at_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:25:23.645343+00:00
-- url     : https://prove2.me/submissions/302d8380-38c5-4959-a2af-1d0492cc25ff

import Mathlib
import Definitions.hex_b1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSphericalVanishingAtIdentity
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_3f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSphericalVanishingAtIdentityStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2a.hex_00.Thm_GlobalTheory_IndSpK_eq_zero_of_KO_invariant_of_apply_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a a' : ℕ) (α β : kˣ →* ℂˣ), ∀ f ∈ indSp a a' α β,
    (∀ u ∈ KO k (Fin (a + a')), ∀ h, f (h * u) = f h) → f 1 = 0 → f = 0 := by
  first | exact @GlobalTheory.IndSpK.eq_zero_of_KO_invariant_of_apply_one | exact GlobalTheory.IndSpK.eq_zero_of_KO_invariant_of_apply_one | (intros; apply GlobalTheory.IndSpK.eq_zero_of_KO_invariant_of_apply_one <;> assumption)
end _root_.GlobalTheory.T
