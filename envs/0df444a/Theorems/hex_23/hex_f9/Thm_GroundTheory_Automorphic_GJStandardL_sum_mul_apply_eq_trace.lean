-- Prove2me | Theorems.hex_23.hex_f9.Thm_GroundTheory_Automorphic_GJStandardL_sum_mul_apply_eq_trace
-- name    : GroundTheory.Automorphic.GJStandardL.sum_mul_apply_eq_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:56:33.006214+00:00
-- url     : https://prove2.me/theorems/23f99bd8-0233-5a2f-a649-124650555c50
-- title:
--   GJStandard L: sum mul apply eq trace
-- statement:
--   The GJStandard L construction uses the sum mul apply eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLFourier.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLFourier.lean#L217-L223

import Mathlib
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding Matrix
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal ValuativeRel nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global GroundTheory.LocalField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.sum_mul_apply_eq_trace (x z : Fin n × Fin n → FiniteAdeleRing (𝓞 K) K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∑ p, x p * z p) v = Matrix.trace (entriesAt v x * entriesAtT v z) := by sorry
