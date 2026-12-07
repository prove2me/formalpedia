-- Prove2me | solution 2 for Formalism.L2.Th1.H.matH_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:36:59.573581+00:00
-- url     : https://prove2.me/submissions/03879ebd-2273-46dd-bcaa-ab845ee2a075

import Definitions.hex_51.hex_c8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SemiCharBasic
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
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
theorem solution {n : Type*} [Fintype n] (h : Matrix n n ℂ) (z w : n → ℂ) :
    matH h z w = ∑ i, ∑ j, z i * h i j * conj (w j) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
