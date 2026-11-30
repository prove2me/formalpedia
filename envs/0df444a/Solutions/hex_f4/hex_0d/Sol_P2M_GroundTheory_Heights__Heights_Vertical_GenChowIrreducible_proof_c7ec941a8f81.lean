-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_proof_c7ec941a8f81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T05:54:06.192076+00:00
-- url     : https://prove2.me/submissions/a846a937-4cea-4626-8bf0-9b00628c974e

import Mathlib
import Definitions.hex_ec.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_StatementsChowNorm
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_45.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PGenChowIrreducible
import Theorems.hex_29.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_map_specRest_1008735764af
import Theorems.hex_e5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_constantCoeff_specRest_439e19de31d5
import Theorems.hex_de.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_parVar_injective_284065df29b8
import Theorems.hex_e0.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_specRest_X_7e3344781ad6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Vertical.GenChowIrreducible
variable {n e : ℕ}
namespace GroundTheory.Heights₂.Heights.Vertical.GenChowIrreducible
theorem _root_.solution (h1 : GroundTheory.Heights₂.Heights.IncIdealPrime.Statement)
    (h2 : GroundTheory.Heights₂.Heights.ChowFormMultiHomog.Statement) : GenChowIrreducible.Statement := by
  intro k _ n e Q g hQ hg

  have hspan : GroundTheory.Heights₂.Heights.incIdeal Q (e + 1) = Ideal.span {g} := by
    ext p
    rw [Ideal.mem_span_singleton, ← hg.2 p]
    simp [GroundTheory.Heights₂.Heights.incIdeal, Submodule.mem_iInf, RingHom.mem_ker]
  have hprime : Prime g := by
    have := h1 k n (e + 1) Q hQ.isPrime hQ.isRelevant
    rw [hspan] at this
    exact (Ideal.span_singleton_prime hg.1).mp this
  obtain ⟨δ, hδ, hhom⟩ := h2 k n (e + 1) Q g hQ hg

  have hren : Prime (rename (parVar e n) g) := by
    have e1 : rename (parVar e n) g = rename ((↑) : Set.range (parVar e n) → _)
        (rename (Equiv.ofInjective _ parVar_injective) g) := by
      rw [rename_rename]; rfl
    rw [e1, prime_rename_iff]
    exact (MulEquiv.prime_iff (renameEquiv k (Equiv.ofInjective _ parVar_injective))).mpr hprime
  have hpP : Prime (specRest (algebraMap k (MvPolynomial (Par e n) k)) g X) := by
    rw [specRest_X]
    exact (MulEquiv.prime_iff (sumAlgEquiv k (Fin n) (Par e n))).mpr hren
  set p := specRest (algebraMap k (MvPolynomial (Par e n) k)) g X with hp
  have hq : specRest (algebraMap k (GenParField k e n)) g (genPar k e n) =
      p.map (algebraMap (MvPolynomial (Par e n) k) (GenParField k e n)) := by
    rw [hp, map_specRest, ← IsScalarTower.algebraMap_eq]; rfl

  let _ : Algebra (MvPolynomial (Fin n) (MvPolynomial (Par e n) k))
      (MvPolynomial (Fin n) (GenParField k e n)) := algebraMvPolynomial
  have hc0 : constantCoeff p = 0 := constantCoeff_specRest _ hδ hhom _
  have hdisj : Disjoint
      (((nonZeroDivisors (MvPolynomial (Par e n) k)).map (C (σ := Fin n)) : Submonoid _) :
        Set (MvPolynomial (Fin n) (MvPolynomial (Par e n) k))) ↑(Ideal.span {p}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hmem
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hmem
    obtain ⟨s, hs⟩ := hmem
    have := congrArg constantCoeff hs
    rw [constantCoeff_C, map_mul, hc0, zero_mul] at this
    exact nonZeroDivisors.ne_zero hr this
  have hpr := IsLocalization.isPrime_of_isPrime_disjoint
    ((nonZeroDivisors (MvPolynomial (Par e n) k)).map (C (σ := Fin n)))
    (MvPolynomial (Fin n) (GenParField k e n)) (Ideal.span {p})
    ((Ideal.span_singleton_prime hpP.ne_zero).mpr hpP) hdisj
  rw [Ideal.map_span, Set.image_singleton, algebraMap_def] at hpr
  have hq0 : p.map (algebraMap (MvPolynomial (Par e n) k) (GenParField k e n)) ≠ 0 := by
    intro h
    apply hpP.ne_zero
    apply map_injective _ (IsFractionRing.injective (MvPolynomial (Par e n) k) (GenParField k e n))
    rw [h, map_zero]
  rw [hq]
  exact ((Ideal.span_singleton_prime hq0).mp hpr).irreducible
end GroundTheory.Heights₂.Heights.Vertical.GenChowIrreducible
