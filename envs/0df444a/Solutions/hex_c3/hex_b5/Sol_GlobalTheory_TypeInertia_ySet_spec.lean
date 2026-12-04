-- Prove2me | solution 1 for GlobalTheory.TypeInertia.ySet_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:45.401359+00:00
-- url     : https://prove2.me/submissions/725b4e72-2c26-482a-8748-0147833da193

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Theorems.hex_52.hex_28.Thm_GlobalTheory_TypeInertia_pow_card_GL_eq_one
import Theorems.hex_06.hex_c9.Thm_GlobalTheory_TypeInertia_mem_rootsBar
import Theorems.hex_0a.hex_7b.Thm_GlobalTheory_TypeInertia_alg_spec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {r N : ℕ} (hr : 1 ≤ r) (hN : Nat.card (GL (Fin r) (ZMod g)) ∣ N) {S : (ZMod g)[X]}
    (hS : S ≠ 0) (hS0 : S.coeff 0 ≠ 0) (hSd : S.natDegree ≤ r) (c : (ZMod g)ˣ) :
    ∀ y ∈ ySet S c, y ≠ 0 ∧ y ^ N = 1 := by
  intro y hy
  rw [ySet, Finset.mem_union, Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hy | rfl | rfl
  · rw [mem_rootsBar hS] at hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [← Polynomial.coeff_zero_eq_aeval_zero', map_eq_zero_iff _ (algebraMap (ZMod g) _).injective] at hy
      exact hS0 hy
    refine ⟨hy0, ?_⟩
    obtain ⟨m, rfl⟩ := hN
    rw [pow_mul, pow_card_GL_eq_one hr hy0 hS hSd hy, one_pow]
  · exact alg_spec hr hN _ c.ne_zero
  · exact alg_spec hr hN _ (c⁻¹).ne_zero
end GlobalTheory.TypeInertia
