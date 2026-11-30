-- Prove2me | Theorems.hex_17.hex_31.Thm_Formalism_L2_Th1_H_ud_radical
-- name    : Formalism.L2.Th1.H.ud_radical
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:01:50.61723+00:00
-- url     : https://prove2.me/theorems/1731e891-8bc7-401f-9f47-1b392e2a3767
-- title:
--   H: ud radical
-- statement:
--   The H construction uses the ud radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyPhaseQuadratic.lean#L153-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyPhaseQuadratic.lean#L153-L182

import Definitions.hex_d1.hex_0c.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_UnitaryConstant
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_09.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyPhaseQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V] {H : Sesq V} {Λ : AddSubgroup V} {α : V → ℂ}
  {δ Ae : V ≃ₗ[ℂ] V}

theorem Formalism.L2.Th1.H.ud_radical (h : UnitaryData H Λ α δ Ae) {x : V} (hx : x ∈ Λ)
    (hb : ∀ x' ∈ Λ, bC H Ae x x' = 1) : x ∈ latA Λ δ Ae := by sorry
