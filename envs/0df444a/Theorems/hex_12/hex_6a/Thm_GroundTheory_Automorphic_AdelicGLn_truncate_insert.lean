-- Prove2me | Theorems.hex_12.hex_6a.Thm_GroundTheory_Automorphic_AdelicGLn_truncate_insert
-- name    : GroundTheory.Automorphic.AdelicGLn.truncate_insert
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:17.033335+00:00
-- url     : https://prove2.me/theorems/126afb79-1543-5b0a-893b-5af97250aa88
-- title:
--   Adelic GLn: truncate insert
-- statement:
--   The Adelic GLn construction uses the truncate insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L220-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L220-L230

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
open Classical

theorem GroundTheory.Automorphic.AdelicGLn.truncate_insert {S : Finset (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S) (y : FiniteRestrictedGL K n) :
    truncate (insert v S) y = truncate S y *
      RestrictedProduct.mulSingle (fun w => GLnLocal.integralGL (w.adicCompletion K) n) v (y v) := by sorry
