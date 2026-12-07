-- Prove2me | Theorems.hex_2e.hex_8b.Thm_GroundTheory_ProfCoh_divisorExponent_of_not_mem
-- name    : GroundTheory.ProfCoh.divisorExponent_of_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:40.829412+00:00
-- url     : https://prove2.me/theorems/2e8bb348-9d7f-565e-89b1-b1b44430d1d9
-- title:
--   Prof Coh: divisor Exponent of not mem
-- statement:
--   The Prof Coh construction uses the divisor Exponent of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L63-L65

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
omit [NumberField K]

theorem GroundTheory.ProfCoh.divisorExponent_of_not_mem (D : sDivisor S) {v : HeightOneSpectrum (𝓞 K)} (h : v ∉ S) :
    divisorExponent D v = D ⟨v, h⟩ := by sorry
