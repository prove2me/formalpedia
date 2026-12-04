-- Prove2me | Theorems.hex_21.hex_f3.Thm_GroundTheory_Automorphic_GodementJacquet_natDegree_prod_one_sub
-- name    : GroundTheory.Automorphic.GodementJacquet.natDegree_prod_one_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:56:48.278258+00:00
-- url     : https://prove2.me/theorems/21f36fc8-94a5-5bad-a343-da38841783f6
-- title:
--   Godement Jacquet: nat Degree prod one sub
-- statement:
--   The Godement Jacquet construction uses the nat Degree prod one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L262-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L262-L271

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}

theorem GroundTheory.Automorphic.GodementJacquet.natDegree_prod_one_sub {m : ℕ} (z : Fin m → ℂˣ) :
    (∏ i, (1 - C (z i : ℂ) * X)).natDegree = m := by sorry
