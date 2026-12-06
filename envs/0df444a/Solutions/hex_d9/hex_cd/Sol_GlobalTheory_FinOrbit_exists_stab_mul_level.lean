-- Prove2me | solution 1 for GlobalTheory.FinOrbit.exists_stab_mul_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:26:05.087704+00:00
-- url     : https://prove2.me/submissions/a7171e92-3a90-4873-88e8-5934497616b8

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_6e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicOrthogonalStabilizerEmbedding
import Definitions.hex_45.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSplitUnitVectorOrthComplement
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDualStatement
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectors
import Theorems.hex_7d.hex_83.Thm_GlobalTheory_FinOrbit_exists_of_split
import Theorems.hex_c0.hex_63.Thm_GlobalTheory_FinOrbit_exists_perp_basis
import Theorems.hex_81.hex_ae.Thm_GlobalTheory_FinOrbit_isPerp_perpSib
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_f6.hex_21.Thm_GlobalTheory_StabUnfold_IsPerp_exists_split
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FinOrbit
end GlobalTheory.FinOrbit
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FinOrbit
end GlobalTheory.FinOrbit
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FinOrbit
variable (I : AutInst) (s : Bool) (x : Fin I.n → I.E) {m : ℕ} (A : Matrix (Fin I.n) (Fin m) I.E)
end GlobalTheory.FinOrbit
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinOrbit
variable (I : AutInst) (s : Bool) (x : Fin I.n → I.E) {m : ℕ} (A : Matrix (Fin I.n) (Fin m) I.E)
theorem solution : ∀ (I : AutInst) (s : Bool) (x : Fin I.n → I.E) (xf g : I.Gf), star x ⬝ᵥ (I.J *ᵥ x) = sgn I.E s → x ∈ lamX I (1, xf) → x ∈ lamX I (1, g) → ∃ h : I.Gf, (I.fmat h *ᵥ fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i)) = (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i)) ∧ ∃ k ∈ I.Kset, g = h * xf * k := by
  intro I s x xf g hx hxf hxg
  have hs : sgn I.E s ≠ 0 := by cases s <;> simp [sgn]
  have hx0 : star x ⬝ᵥ (I.J *ᵥ x) ≠ 0 := by rw [hx]; exact hs
  obtain ⟨m, A, hm, hxA, hd⟩ := exists_perp_basis I.J I.J_det x hx0
  have hP := isPerp_perpSib I s x A hm hx hxA hd xf hxf
  have hPg := isPerp_perpSib I s x A hm hx hxA hd g hxg
  have hl := exists_sib I s x A hm hx hxA hd g hxg
    ((lamX I (1, g)).comap ((Matrix.toLin' A).restrictScalars (𝓞 I.E))) fun _ => Iff.rfl
  exact exists_of_split I s x (perpSib I s x A hm hx hxA hd xf hxf) A xf hP
    ((lamX I (1, g)).comap ((Matrix.toLin' A).restrictScalars (𝓞 I.E))) hl.2.1 hl.1 hl.2.2 g
    fun y hy => hPg.exists_split hy
