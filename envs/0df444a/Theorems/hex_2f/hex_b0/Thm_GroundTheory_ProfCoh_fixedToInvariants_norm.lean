-- Prove2me | Theorems.hex_2f.hex_b0.Thm_GroundTheory_ProfCoh_fixedToInvariants_norm
-- name    : GroundTheory.ProfCoh.fixedToInvariants_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:32:24.920289+00:00
-- url     : https://prove2.me/theorems/2fb08a67-4582-5b93-877f-8aee4f46b8b4
-- title:
--   Prof Coh: fixed To Invariants norm
-- statement:
--   The Prof Coh construction uses the fixed To Invariants norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L75-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L75-L91

import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.CupSymbolPrime
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem GroundTheory.ProfCoh.fixedToInvariants_norm (S : OpenSubgroup Gal(Ω/K)) (x : Abstract.fixedModule Ωˣ (S : Subgroup Gal(Ω/K))) :
    fixedToInvariants ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))
        (Abstract.norm Ωˣ ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)) (S : Subgroup Gal(Ω/K)) x) =
      invariantsNormLE (galUnitsZ K Ω) (le_top : S ≤ ⊤) (fixedToInvariants (S : Subgroup Gal(Ω/K)) x) := by sorry
