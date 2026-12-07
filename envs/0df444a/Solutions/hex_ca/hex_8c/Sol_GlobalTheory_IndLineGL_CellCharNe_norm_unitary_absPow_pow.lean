-- Prove2me | solution 1 for GlobalTheory.IndLineGL.CellCharNe.norm_unitary_absPow_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:56:39.275126+00:00
-- url     : https://prove2.me/submissions/a721d864-b8c6-40ff-9592-198d6ed3c09f

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_23.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinct
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_a2.hex_37.Thm_GlobalTheory_SmGL_val_absPow_ofReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.CellCharNe
open GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL.CellCharNe
theorem _root_.solution (χ : kˣ →* ℂˣ) (hχ : ∀ x, ‖((χ x : ℂˣ) : ℂ)‖ = 1) (s : ℝ) (n : ℕ) (t : kˣ) :
    ‖((((χ * absPow k (s : ℂ)) t ^ n : ℂˣ)) : ℂ)‖ = nabs k t ^ ((n : ℝ) * s) := by
  rw [Units.val_pow_eq_pow_val, norm_pow, MonoidHom.mul_apply, Units.val_mul, norm_mul, hχ, one_mul,
    val_absPow_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (nabs_pos' k t).le _),
    ← Real.rpow_natCast, ← Real.rpow_mul (nabs_pos' k t).le, mul_comm]
end GlobalTheory.IndLineGL.CellCharNe
