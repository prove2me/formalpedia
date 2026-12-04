-- Prove2me | Theorems.hex_21.hex_92.Thm_GroundTheory_Automorphic_Spherical_evalAt_comp_satakeTransform_eq_iff
-- name    : GroundTheory.Automorphic.Spherical.evalAt_comp_satakeTransform_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:00.15191+00:00
-- url     : https://prove2.me/theorems/21928296-40ee-5785-b06e-c1b23f17997c
-- title:
--   Spherical: eval At comp satake Transform eq iff
-- statement:
--   The Spherical construction uses the eval At comp satake Transform eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L88-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L88-L98

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.evalAt_comp_satakeTransform_eq_iff (z z' : Fin n → ℂˣ) :
    (evalAt z).comp (satakeTransform μ (F := F) (n := n)) = (evalAt z').comp (satakeTransform μ) ↔
      ∃ σ : Equiv.Perm (Fin n), z' = z ∘ σ := by sorry
