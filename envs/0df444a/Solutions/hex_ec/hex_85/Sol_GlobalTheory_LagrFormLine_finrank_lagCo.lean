-- Prove2me | solution 1 for GlobalTheory.LagrFormLine.finrank_lagCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:13:04.593937+00:00
-- url     : https://prove2.me/submissions/b8e195d0-8d38-489e-8288-d5922894e388

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlace
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Theorems.hex_33.hex_9e.Thm_GlobalTheory_LagrFormLine_finrank_eq
import Theorems.hex_25.hex_89.Thm_GlobalTheory_LagrFormLine_lagCo_isotropic
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.LinPair
noncomputable section
open GlobalTheory GlobalTheory.LagrFormLine
open MeasureTheory ValuativeRel
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E}
  {α β ν κ : Type} [Fintype α] [Fintype β] [Fintype ν] [Fintype κ] {ξ : E} {JA : Matrix α α E} {JB : Matrix β β E}
namespace GlobalTheory.LagrFormLine
theorem _root_.solution [DecidableEq β] [DecidableEq ν] (co : Darboux (symp c ξ JA JB) κ) {C : Matrix β ν E}
    (h : IsLagr c JB C) : Module.finrank k (lagCo co C) = Fintype.card κ := by
  obtain ⟨h0, Cx, M, hx, h1, -⟩ := h
  refine finrank_eq _ (lagCo co Cx) (lagCo_isotropic co h0) (lagCo_isotropic co hx) ?_
  rw [← Matrix.fromRows_toRows M, Matrix.fromCols_mul_fromRows] at h1
  rw [eq_top_iff]
  intro w _
  obtain ⟨u, rfl⟩ := co.e.surjective w
  have hu : u = u * M.toRows₁ᵀ * Cᵀ + u * M.toRows₂ᵀ * Cxᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← Matrix.transpose_add, h1, Matrix.transpose_one, Matrix.mul_one]
  rw [hu, map_add]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
end GlobalTheory.LagrFormLine
