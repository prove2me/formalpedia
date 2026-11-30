-- Prove2me | solution 1 for GlobalTheory.FiniteAdm.exists_pow_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:57:10.099425+00:00
-- url     : https://prove2.me/submissions/a249e05a-7846-4b5d-9a90-89fbb4050080

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_AdmLoc_SameSS_congr
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open scoped Pointwise
open GlobalTheory GlobalTheory.FiniteAdm
variable {O G : Type} [CommRing O] [Group G]
namespace GlobalTheory.FiniteAdm
theorem _root_.solution [IsLocalRing O] {c : O} (hc : ¬ IsUnit c) (X : Type) [AddCommGroup X]
    [Module O X] [Finite X] : ∃ a : ℕ, 1 ≤ a ∧ ∀ x : X, c ^ a • x = 0 := by
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => fun x : X => c ^ n • x)
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm h.symm (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hu : IsUnit (1 - c ^ (k + 1)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ fun h => hc ((isUnit_pow_iff (by omega)).mp h)
  refine ⟨m + 1, by omega, fun x => ?_⟩
  have h1 : c ^ m • x = c ^ (m + k + 1) • x := congrFun h x
  have h2 : (1 - c ^ (k + 1)) • c ^ m • x = 0 := by
    rw [sub_smul, one_smul, smul_smul, ← pow_add, h1, sub_eq_zero]
    congr 2
    omega
  rw [pow_succ', mul_smul, (hu.smul_eq_zero).mp h2, smul_zero]
end GlobalTheory.FiniteAdm
