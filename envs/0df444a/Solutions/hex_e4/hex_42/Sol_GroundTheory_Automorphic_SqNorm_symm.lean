-- Prove2me | solution 1 for GroundTheory.Automorphic.SqNorm.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:52:41.66095+00:00
-- url     : https://prove2.me/submissions/2a7bccf4-7400-4f4d-a6c0-dcde8bed533d

import Mathlib
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Theorems.hex_77.hex_c3.Thm_GroundTheory_Automorphic_sqNorm_of_eq_sq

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
open GroundTheory.LocalField ValuativeRel
variable {F : Type*} [Field F]
variable (h2 : (2 : F) ≠ 0)
include h2
namespace GroundTheory.Automorphic
namespace SqNorm
theorem _root_.solution {s u : F} (hu : u ≠ 0) (h : SqNorm s u) : SqNorm u s := by
  obtain ⟨x, y, hxy⟩ := h
  by_cases hy : y = 0
  · subst hy
    have hux : u = x ^ 2 := by rw [← hxy]; ring
    have hx : x ≠ 0 := by
      rintro rfl
      exact hu (by rw [hux]; ring)
    exact sqNorm_of_eq_sq h2 hux hx s
  · refine ⟨x / y, 1 / y, ?_⟩
    field_simp
    rw [← hxy]
    ring
end SqNorm
end GroundTheory.Automorphic
