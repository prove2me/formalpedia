-- Prove2me | solution 1 for GlobalTheory.PD.Model.isPd_xs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:55:16.920796+00:00
-- url     : https://prove2.me/submissions/ac80133f-c149-41aa-825e-64dc56f46cf5

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
import Theorems.hex_8d.hex_43.Thm_GlobalTheory_PD_Model_xs_ne
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
namespace GlobalTheory.PD.Model
theorem _root_.solution : IsPd k (xs k d) where
  ne := xs_ne k d
  indep := by

    have h : (fun j : Fin d => xs k d j.succ / xs k d 0) =
        (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (Fd k d)) ∘ MvPolynomial.X := by
      funext j
      simp [xs]
    rw [h]
    exact (MvPolynomial.algebraicIndependent_X (Fin d) k).map' (IsFractionRing.injective _ _)
  gen := by
    rw [eq_top_iff]
    intro z _

    have key : ∀ p : MvPolynomial (Fin d) k, algebraMap _ (Fd k d) p ∈
        IntermediateField.adjoin k (Set.range fun j : Fin d => xs k d j.succ / xs k d 0) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have e : algebraMap (MvPolynomial (Fin d) k) (Fd k d) (MvPolynomial.C a) = algebraMap k (Fd k d) a := by
          rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (Fd k d), MvPolynomial.algebraMap_eq]
        rw [e]
        exact IntermediateField.algebraMap_mem _ a
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p n hp =>
        rw [map_mul]
        refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨n, ?_⟩)
        simp [xs]
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin d) k) z
    exact div_mem (key a) (key b)
end GlobalTheory.PD.Model
