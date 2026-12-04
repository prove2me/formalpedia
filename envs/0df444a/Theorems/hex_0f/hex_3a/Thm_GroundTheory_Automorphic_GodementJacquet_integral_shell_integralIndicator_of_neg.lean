-- Prove2me | Theorems.hex_0f.hex_3a.Thm_GroundTheory_Automorphic_GodementJacquet_integral_shell_integralIndicator_of_neg
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_shell_integralIndicator_of_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:20:51.113711+00:00
-- url     : https://prove2.me/theorems/0f3aa27d-b9b9-5340-8905-552b58c3b569
-- title:
--   Godement Jacquet: integral shell integral Indicator of neg
-- statement:
--   The Godement Jacquet construction uses the integral shell integral Indicator of neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L171-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L171-L186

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

theorem GroundTheory.Automorphic.GodementJacquet.integral_shell_integralIndicator_of_neg (μ : Measure (GL (Fin n) F))
    (f : GL (Fin n) F → ℂ) (s : ℂ) {k : ℤ} (hk : k < 0) :
    ∫ g in {g : GL (Fin n) F | ordDet g = k},
        integralIndicator F n (g : Matrix (Fin n) (Fin n) F) * f g * detPow g s ∂μ = 0 := by sorry
