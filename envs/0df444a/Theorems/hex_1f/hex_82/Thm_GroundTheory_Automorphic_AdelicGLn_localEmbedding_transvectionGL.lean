-- Prove2me | Theorems.hex_1f.hex_82.Thm_GroundTheory_Automorphic_AdelicGLn_localEmbedding_transvectionGL
-- name    : GroundTheory.Automorphic.AdelicGLn.localEmbedding_transvectionGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:10.688011+00:00
-- url     : https://prove2.me/theorems/1f822026-ca7c-5deb-8a46-688bbab7de9e
-- title:
--   Adelic GLn: local Embedding transvection GL
-- statement:
--   The Adelic GLn construction uses the local Embedding transvection GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L154-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L154-L176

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

theorem GroundTheory.Automorphic.AdelicGLn.localEmbedding_transvectionGL (v : HeightOneSpectrum (𝓞 K))
    (t : TransvectionStruct (Fin n) (v.adicCompletion K)) :
    localEmbedding v (transvectionGL _ _ t) = transvectionGL (Fin n) (FiniteAdeleRing (𝓞 K) K)
      ⟨t.i, t.j, t.hij, finiteAdeleSingleAdd v t.c⟩ := by sorry
