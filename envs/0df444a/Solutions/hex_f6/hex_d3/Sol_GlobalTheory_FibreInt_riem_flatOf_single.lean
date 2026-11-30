-- Prove2me | solution 1 for GlobalTheory.FibreInt.riem_flatOf_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:29:08.721432+00:00
-- url     : https://prove2.me/submissions/06802158-613a-45db-8194-ad2c120cc44b

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivativeStatement
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePowerEqFactorialDetStatement
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne
import Theorems.hex_f4.hex_cd.Thm_GlobalTheory_FibreInt_flatOf_single_one
import Theorems.hex_a3.hex_8a.Thm_GlobalTheory_FibreInt_flatOf_single_I

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FibreInt
namespace GlobalTheory.FibreInt
theorem _root_.solution {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) (hs : τ0.IsSymm) (i j : Fin g) :
    riem (flatOf τ0 (Pi.single i 1)) (flatOf τ0 (Pi.single j 1)) = 0 ∧
    riem (flatOf τ0 (Pi.single i Complex.I)) (flatOf τ0 (Pi.single j Complex.I)) = 0 ∧
    riem (flatOf τ0 (Pi.single i 1)) (flatOf τ0 (Pi.single j Complex.I)) =
      (τ0.map Complex.im)⁻¹ j i := by
  rw [flatOf_single_one, flatOf_single_one, flatOf_single_I, flatOf_single_I]
  refine ⟨by simp [riem], ?_, ?_⟩
  · have hX : (τ0.map Complex.re).IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.transpose_map, hs.eq]
    set X := τ0.map Complex.re
    set a := (τ0.map Complex.im)⁻¹ i
    set c := (τ0.map Complex.im)⁻¹ j
    have e : riem (Sum.elim a (-(a ᵥ* X))) (Sum.elim c (-(c ᵥ* X))) =
        -((a ᵥ* X) ⬝ᵥ c) + (c ᵥ* X) ⬝ᵥ a := by
      simp only [riem, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, dotProduct,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : (c ᵥ* X) ⬝ᵥ a = (a ᵥ* X) ⬝ᵥ c := by
      rw [← Matrix.dotProduct_mulVec c, dotProduct_comm, ← Matrix.vecMul_transpose, hX.eq]
    rw [e, e2]
    ring
  · simp [riem, Pi.single_apply]
end GlobalTheory.FibreInt
