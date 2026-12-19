-- Prove2me | Theorems.hex_30.hex_64.Thm_P2M_GlobalTheory_InertiaClosed_continuous_toZModPow__9f88c0786ecf
-- name    : P2M_GlobalTheory_InertiaClosed_continuous_toZModPow__9f88c0786ecf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:16:48.555138+00:00
-- url     : https://prove2.me/theorems/3064364b-bb4b-5568-a9e2-7a0985c90ac3
-- title:
--   P2 M Global Theory Inertia Closed continuous to ZMod Pow  9f88c0786ecf: P2 M Global Theory Inertia Closed continuous to ZMod Pow  9f88c0786ecf
-- statement:
--   The P2 M Global Theory Inertia Closed continuous to ZMod Pow  9f88c0786ecf construction uses the P2 M Global Theory Inertia Closed continuous to ZMod Pow  9f88c0786ecf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsClosedInertiaCyclotomicKernel.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsClosedInertiaCyclotomicKernel.lean#L62-L70

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_36.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToZModPow
import Definitions.hex_0d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
open GlobalTheory GlobalTheory.InertiaClosed
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem P2M_GlobalTheory_InertiaClosed_continuous_toZModPow__9f88c0786ecf (l : ℕ) [hl : Fact l.Prime] (n : ℕ) :
    Continuous (PadicInt.toZModPow (p := l) n) := by sorry

alias «GlobalTheory».«InertiaClosed».«continuous_toZModPow'» := P2M_GlobalTheory_InertiaClosed_continuous_toZModPow__9f88c0786ecf
