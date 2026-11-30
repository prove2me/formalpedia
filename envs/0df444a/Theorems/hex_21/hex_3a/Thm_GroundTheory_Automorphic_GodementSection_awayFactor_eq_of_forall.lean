-- Prove2me | Theorems.hex_21.hex_3a.Thm_GroundTheory_Automorphic_GodementSection_awayFactor_eq_of_forall
-- name    : GroundTheory.Automorphic.GodementSection.awayFactor_eq_of_forall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:20:51.334868+00:00
-- url     : https://prove2.me/theorems/213a3b96-7c1d-5463-8d71-c2c1685de5de
-- title:
--   Godement Section: away Factor eq of forall
-- statement:
--   The Godement Section construction uses the away Factor eq of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L355-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L355-L363

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.awayFactor_eq_of_forall (μ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : ℂ) {b c : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (h : ∀ w ∉ S, finiteComponent w b = finiteComponent w c) :
    awayFactor μ S z b = awayFactor μ S z c := by sorry
