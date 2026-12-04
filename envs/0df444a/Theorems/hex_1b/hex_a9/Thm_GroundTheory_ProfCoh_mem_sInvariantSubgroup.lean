-- Prove2me | Theorems.hex_1b.hex_a9.Thm_GroundTheory_ProfCoh_mem_sInvariantSubgroup
-- name    : GroundTheory.ProfCoh.mem_sInvariantSubgroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:53:16.079633+00:00
-- url     : https://prove2.me/theorems/1ba90613-2207-5e77-8f9d-192ebd9dc435
-- title:
--   Prof Coh: mem s Invariant Subgroup
-- statement:
--   The Prof Coh construction uses the mem s Invariant Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SDivisor.lean#L256-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SDivisor.lean#L256-L258

import Mathlib
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Definitions.hex_de.hex_c5.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SPicDefs
import Definitions.hex_d6.hex_20.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ValuationTransport
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
omit [IsGalois F Ω]

theorem GroundTheory.ProfCoh.mem_sInvariantSubgroup {x : (maxUnramifiedOutside F Ω S)ˣ} :
    x ∈ sInvariantSubgroup Ω S ↔ IsSInvariant S x := by sorry
