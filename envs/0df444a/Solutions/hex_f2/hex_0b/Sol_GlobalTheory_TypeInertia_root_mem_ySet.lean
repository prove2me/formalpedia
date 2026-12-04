-- Prove2me | solution 1 for GlobalTheory.TypeInertia.root_mem_ySet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:31:59.052946+00:00
-- url     : https://prove2.me/submissions/9b446ea9-24ea-4583-8258-82339eded554

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Theorems.hex_06.hex_c9.Thm_GlobalTheory_TypeInertia_mem_rootsBar
import Theorems.hex_43.hex_61.Thm_GlobalTheory_TypeInertia_alg_mem_ySet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeInertia
variable {D : D7}
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.TypeInertia
theorem _root_.solution {S : (ZMod g)[X]} (hS : S ≠ 0) {c u : (ZMod g)ˣ} (hu : u = c ∨ u = c⁻¹) (t : ℕ)
    {y : Formalism.CyclotomicNorms.Fbar g} (hy : y ∈ Formalism.CyclotomicNorms.rootsBar (S * (X - C (u : ZMod g)) ^ t)) : y ∈ ySet S c := by
  have hne : S * (X - C (u : ZMod g)) ^ t ≠ 0 := mul_ne_zero hS (pow_ne_zero _ (X_sub_C_ne_zero _))
  rw [mem_rootsBar hne, map_mul, map_pow, mul_eq_zero] at hy
  rcases hy with hy | hy
  · unfold ySet
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_rootsBar hS).2 hy))
  · have h1 : aeval y (X - C (u : ZMod g)) = 0 := by
      by_contra hne; exact pow_ne_zero t hne hy
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h1
    rw [h1]; exact alg_mem_ySet S hu
end GlobalTheory.TypeInertia
