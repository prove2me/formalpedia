-- Prove2me | Theorems.hex_29.hex_6e.Thm_GroundTheory_Automorphic_AdelicGLn_finiteAdele_add_apply
-- name    : GroundTheory.Automorphic.AdelicGLn.finiteAdele_add_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:25.799138+00:00
-- url     : https://prove2.me/theorems/296eeb1a-18bb-57d6-ba0a-e6b83b706c3f
-- title:
--   Adelic GLn: finite Adele add apply
-- statement:
--   The Adelic GLn construction uses the finite Adele add apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L114-L116

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
variable {K n}

theorem GroundTheory.Automorphic.AdelicGLn.finiteAdele_add_apply (x y : FiniteAdeleRing (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) :
    (x + y) v = x v + y v := by sorry
