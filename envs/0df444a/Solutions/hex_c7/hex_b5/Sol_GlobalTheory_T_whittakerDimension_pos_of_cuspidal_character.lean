-- Prove2me | solution 1 for GlobalTheory.T.whittakerDimension_pos_of_cuspidal_character
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:36:51.876319+00:00
-- url     : https://prove2.me/submissions/f20c0237-1ef2-44ea-a376-717cdb66fa3f

import Mathlib
import Definitions.hex_a9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionPosOfCuspidalCharacter
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_d6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionPosOfCuspidalCharacterStatement
import Theorems.hex_c8.hex_ec.Thm_GlobalTheory_T_classFunction_degree_eq_sum_derivatives
import Theorems.hex_52.hex_dd.Thm_GlobalTheory_T_groupAlgebraTrace_idempotent_and_irreducible_degree
import Theorems.hex_9d.hex_3b.Thm_GlobalTheory_T_harishChandraRestrictionTwoBlock_cuspidal_eq_zero
import Theorems.hex_64.hex_f3.Thm_GlobalTheory_T_whittakerJacquetIdempotents_properties_primeField
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.Generic
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.Generic
end
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.Generic
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.Generic
end
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.Generic
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.Generic
end
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.Generic
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.Generic
end
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (d : ℕ) (χ : Gn g d → ℂ), IsCusp χ → ∃ m : ℕ, 0 < m ∧ wh ψ χ = m := by
  first | exact @GlobalTheory.GLq.wh_cusp_pos | exact GlobalTheory.GLq.wh_cusp_pos | (intros; apply GlobalTheory.GLq.wh_cusp_pos <;> assumption)
