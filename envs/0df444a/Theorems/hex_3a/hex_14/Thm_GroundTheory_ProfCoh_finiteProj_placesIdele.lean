-- Prove2me | Theorems.hex_3a.hex_14.Thm_GroundTheory_ProfCoh_finiteProj_placesIdele
-- name    : GroundTheory.ProfCoh.finiteProj_placesIdele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:48.38991+00:00
-- url     : https://prove2.me/theorems/3a14aadb-5def-5166-b426-c3e34f4ef31d
-- title:
--   Prof Coh: finite Proj places Idele
-- statement:
--   The Prof Coh construction uses the finite Proj places Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L43-L55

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
open Classical

theorem GroundTheory.ProfCoh.finiteProj_placesIdele [Finite S] (a : ∀ w : S, (w.1.adicCompletion K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    finiteProj v (placesIdele S a) = if h : v ∈ S then a ⟨v, h⟩ else 1 := by sorry
