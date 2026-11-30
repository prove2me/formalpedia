-- Prove2me | solution 1 for GlobalTheory.UCls.NormOne.exists_nat_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:35:27.311911+00:00
-- url     : https://prove2.me/submissions/36268069-ca0f-4f6b-93bb-aa0f0a0b1367

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleQuadraticExistsUnitEqMulSg
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_UCls_NormOne_one_tmul_natCast
import Theorems.hex_c4.hex_e5.Thm_GlobalTheory_UCls_NormOne_one_tmul_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_0b.Thm_GlobalTheory_AdIdem_exists_eq_one_tmul_add
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_AdIdem_exists_nat_mul_integral
import Theorems.hex_bd.hex_cf.Thm_GlobalTheory_AdLat_one_tmul_mem_adelicCompletionOfElementSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.NormOne
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UCls.NormOne
theorem _root_.solution (z : RA F E) :
    ∃ d : ℕ, 0 < d ∧ (d : RA F E) * z ∈ hat1 F (Set.range (algebraMap (𝓞 E) E)) := by
  obtain ⟨x, h, hh, rfl⟩ := GlobalTheory.AdIdem.exists_eq_one_tmul_add F E z
  obtain ⟨d, hd, hx⟩ := GlobalTheory.AdIdem.exists_nat_mul_integral E x
  refine ⟨d, hd, ?_⟩
  rw [mul_add]
  refine add_mem ?_ ?_
  · rw [← one_tmul_natCast, ← one_tmul_mul]
    exact one_tmul_mem_adelicCompletionOfElementSet F hx
  · rw [← nsmul_eq_mul]; exact nsmul_mem hh d
end GlobalTheory.UCls.NormOne
