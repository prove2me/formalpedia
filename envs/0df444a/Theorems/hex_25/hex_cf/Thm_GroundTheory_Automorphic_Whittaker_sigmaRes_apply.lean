-- Prove2me | Theorems.hex_25.hex_cf.Thm_GroundTheory_Automorphic_Whittaker_sigmaRes_apply
-- name    : GroundTheory.Automorphic.Whittaker.sigmaRes_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:13.495496+00:00
-- url     : https://prove2.me/theorems/25cfc3c3-70ce-5e36-9952-83c9dd4a6349
-- title:
--   Whittaker: sigma Res apply
-- statement:
--   The Whittaker construction uses the sigma Res apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteAdelicGroups.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteAdelicGroups.lean#L63-L64

import Mathlib
import Definitions.hex_61.hex_2c.Def_GroundTheory_AutomorphicForms_WhittakerLocal
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d5.hex_8b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter Set
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)

theorem GroundTheory.Automorphic.Whittaker.sigmaRes_apply (x : FinRes K n) (v : HeightOneSpectrum (𝓞 K)) :
    sigmaRes K n x v = sigma (x v) := by sorry

attribute [defeq] GroundTheory.Automorphic.Whittaker.sigmaRes_apply
