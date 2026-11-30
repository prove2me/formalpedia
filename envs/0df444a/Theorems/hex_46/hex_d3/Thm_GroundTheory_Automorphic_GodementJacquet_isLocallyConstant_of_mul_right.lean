-- Prove2me | Theorems.hex_46.hex_d3.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_of_mul_right
-- name    : GroundTheory.Automorphic.GodementJacquet.isLocallyConstant_of_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:10:13.590058+00:00
-- url     : https://prove2.me/theorems/46d305d9-1a96-5c79-b7c3-9362e00db071
-- title:
--   Godement Jacquet: is Locally Constant of mul right
-- statement:
--   The Godement Jacquet construction uses the is Locally Constant of mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJZetaCore.lean#L134-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJZetaCore.lean#L134-L142

import Mathlib
import Definitions.hex_ef.hex_7d.Def_GroundTheory_AutomorphicForms_GL2_GJInducedCoeff
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
omit [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]

theorem GroundTheory.Automorphic.GodementJacquet.isLocallyConstant_of_mul_right {γ : Type*} {K : Subgroup (GL (Fin n) F)}
    (hKo : IsOpen (K : Set (GL (Fin n) F))) {f : GL (Fin n) F → γ}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) : IsLocallyConstant f := by sorry
