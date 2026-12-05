-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Off.inj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:29:23.500049+00:00
-- url     : https://prove2.me/submissions/813aa46a-a524-479f-907a-aa1fbfbb36ab

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
variable {C : Matrix (Fin n) (Fin n) E} {m : UA σ Y.J}
variable {γ x : G2 σ Y} {A B : Matrix (Fin n) (Fin n) (AE F E)}
theorem solution (h : mat2 γ⁻¹ * dC n (AE F E) = fromRows A B) {Z : Matrix (Fin n) (Fin n) (AE F E)} (a : A * Z = 0) (b : B * Z = 0) :
    Z = 0 := by
  have : mat2 γ * (fromRows A B * Z) = 0 := by rw [fromRows_mul, a, b]; simp
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show mat2 γ * mat2 γ⁻¹ = 1 from γ.1.mul_inv, Matrix.one_mul, dC, diagCols,
    fromRows_mul] at this
  exact ext fun i j => by simpa using congrFun (congrFun this (.inl i)) j
