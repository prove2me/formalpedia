-- Prove2me | solution 1 for GlobalTheory.UCls.Model.classNo_rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:17:21.221262+00:00
-- url     : https://prove2.me/submissions/068f38f0-0725-4e0f-9f50-91f96be92477

import Mathlib.Data.Quot
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ)

theorem solution (G : Matrix (Fin 0) (Fin 0) E) (L : Set (Fin 0 → E)) :
    classNo c G L M = 1 := by
  unfold classNo
  apply ENat.card_eq_one_iff_unique.mpr
  refine ⟨{ default := Quot.mk _ ⟨1, ?_⟩, uniq := fun _ => Subsingleton.elim _ _ }⟩
  simp [IsUA]
