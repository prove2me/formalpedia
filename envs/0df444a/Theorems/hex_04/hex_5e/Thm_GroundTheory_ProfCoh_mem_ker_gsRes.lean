-- Prove2me | Theorems.hex_04.hex_5e.Thm_GroundTheory_ProfCoh_mem_ker_gsRes
-- name    : GroundTheory.ProfCoh.mem_ker_gsRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:25.08518+00:00
-- url     : https://prove2.me/theorems/045e8a78-d2e7-5fa6-9dd4-bbd81830add1
-- title:
--   Prof Coh: mem ker gs Res
-- statement:
--   The Prof Coh construction uses the mem ker gs Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateInfinite/Restrict.lean#L79-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateInfinite/Restrict.lean#L79-L94

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_90.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Restrict
import Theorems.hex_79.hex_77.Thm_GroundTheory_ProfCoh_maxUnramifiedOutside_mono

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
open NumberField IsDedekindDomain
noncomputable section
universe u
variable {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  {S T U : Set (HeightOneSpectrum (𝓞 K))}

theorem GroundTheory.ProfCoh.mem_ker_gsRes (h : T ⊆ S) (σ : galUnramifiedOutside K Ω S) :
    σ ∈ (gsRes (Ω := Ω) h).ker ↔
      ∀ x : maxUnramifiedOutside K Ω T, σ ⟨x, maxUnramifiedOutside_mono h x.2⟩ =
        ⟨x, maxUnramifiedOutside_mono h x.2⟩ := by sorry
