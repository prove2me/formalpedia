-- Prove2me | Theorems.hex_3a.hex_0f.Thm_UpperTheory_V_B1_cycN_eq_iff
-- name    : UpperTheory.V.B1.cycN_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:49.489689+00:00
-- url     : https://prove2.me/theorems/3a0f49a9-7196-5793-be37-7f5c8a4cd7de
-- title:
--   B1: cyc N eq iff
-- statement:
--   The B1 construction uses the cyc N eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CyclotomicInertiaSpan/OnePrimeOfTop.lean#L39-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CyclotomicInertiaSpan/OnePrimeOfTop.lean#L39-L54

import Definitions.hex_38.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_GenLeOfFintype
import Definitions.hex_cc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_OnePrimeOfTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open UpperTheory UpperTheory.V
open UpperTheory.V.B1
variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (N : ℕ) [NeZero N]

theorem UpperTheory.V.B1.cycN_eq_iff (g : G F Ω) (b : (ZMod N)ˣ) :
    cycN F Ω N g = b ↔ ∀ ζ : Ω, ζ ^ N = 1 → g ζ = ζ ^ (b : ZMod N).val := by sorry
