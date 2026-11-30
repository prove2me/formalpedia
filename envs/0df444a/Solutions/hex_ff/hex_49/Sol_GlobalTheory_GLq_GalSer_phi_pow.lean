-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.phi_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:22:33.082776+00:00
-- url     : https://prove2.me/submissions/c74a76d2-f04d-4020-8190-6aa5a13004f6

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_GLq_GalSer_finOrder
import Theorems.hex_d2.hex_27.Thm_GlobalTheory_GLq_GalSer_teich_zero
import Theorems.hex_d0.hex_4a.Thm_GlobalTheory_GLq_GalSer_teich_injective
import Theorems.hex_36.hex_dd.Thm_GlobalTheory_GLq_GalSer_map_eq_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.GalSer
theorem _root_.solution (L : LabelDatum g) (τ : ℂ ≃+* ℂ) (x : Fbar g) :
    ∃ a : ℕ, phi L τ x = x ^ a ∧ τ (L.teich x) = L.teich (x ^ a) := by
  have h : ∃ a : ℕ, τ (L.teich x) = L.teich (x ^ a) := by
    by_cases hx : x = 0
    · exact ⟨1, by rw [hx, pow_one, teich_zero, map_zero]⟩
    · obtain ⟨a, ha⟩ := map_eq_pow (τ : ℂ →* ℂ) (L.teich.isOfFinOrder (finOrder hx))
      exact ⟨a, by rw [map_pow]; exact ha⟩
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [phi, ha]; exact Function.leftInverse_invFun (teich_injective L) _, ha⟩
end GlobalTheory.GLq.GalSer
