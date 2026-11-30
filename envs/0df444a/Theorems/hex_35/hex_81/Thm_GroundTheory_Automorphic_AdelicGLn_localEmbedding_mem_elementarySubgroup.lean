-- Prove2me | Theorems.hex_35.hex_81.Thm_GroundTheory_Automorphic_AdelicGLn_localEmbedding_mem_elementarySubgroup
-- name    : GroundTheory.Automorphic.AdelicGLn.localEmbedding_mem_elementarySubgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:11.115411+00:00
-- url     : https://prove2.me/theorems/358135a6-0eee-5730-9897-e0e4cf3a61da
-- title:
--   Adelic GLn: local Embedding mem elementary Subgroup
-- statement:
--   The Adelic GLn construction uses the local Embedding mem elementary Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L178-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L178-L187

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

theorem GroundTheory.Automorphic.AdelicGLn.localEmbedding_mem_elementarySubgroup (v : HeightOneSpectrum (𝓞 K))
    {x : GL (Fin n) (v.adicCompletion K)} (hx : Matrix.GeneralLinearGroup.det x = 1) :
    localEmbedding v x ∈ elementarySubgroup (Fin n) (FiniteAdeleRing (𝓞 K) K) := by sorry
