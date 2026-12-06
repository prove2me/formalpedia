-- Prove2me | solution 1 for UpperTheory.V.Pa.finAm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:54:51.058726+00:00
-- url     : https://prove2.me/submissions/f392c930-1994-4505-ab6b-06617b57f064

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_5e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AmFin
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_FinAm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_81.hex_7b.Thm_GlobalTheory_Published_TameSymbol_of_equiv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_00.hex_81.Thm_UpperTheory_V_Pa_am_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (n : ℕ) (x : NP F n) (m g : ℕ), Finite (x.Am m) ∧ Nat.card (x.Am m) = Nat.card x.K ^ m ∧ Finite (DD (x.Am m) g) ∧ (∀ y : x.Am m, l • y = 0) ∧ (∀ y : DD (x.Am m) g, l • y = 0) ∧ (algebraMap x.A (x.Am m) x.t) ^ m = 0 ∧ (algebraMap x.A (DD (x.Am m) g) x.t) ^ m = 0 ∧ (l ≠ 2 → IsUnit (2 : x.A)) ∧ CharP x.K l := by
  intro l _ F n x m g
  obtain ⟨h1, h2, -, -, h5, -⟩ := UpperTheory.V.Pa.am_fin l F n x m g
  have hA : (l : x.A) = 0 := h5
  have e : (l : x.K) = 0 := by
    have := congrArg (PowerSeries.constantCoeff (R := x.K)) hA
    rwa [map_natCast, map_zero] at this
  have hc : CharP x.K l := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 e
  have hAm : (l : x.Am m) = 0 := by
    rw [← map_natCast (algebraMap x.A (x.Am m)), hA, map_zero]
  have hDD : (l : DD (x.Am m) g) = 0 := by
    rw [← map_natCast (DD.C (X := x.Am m) (g := g)), hAm, map_zero]
  haveI := h1
  have ht : (algebraMap x.A (x.Am m) x.t) ^ m = 0 := by
    rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  refine ⟨h1, h2, Finite.of_equiv _ DD.equiv.symm, fun y => by rw [nsmul_eq_mul, hAm, zero_mul],
    fun y => by rw [nsmul_eq_mul, hDD, zero_mul], ht, ?_, ?_, hc⟩
  · show (DD.C (algebraMap x.A (x.Am m) x.t)) ^ m = 0
    rw [← map_pow, ht, map_zero]
  · intro hl
    show IsUnit (2 : PowerSeries x.K)
    rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
    apply Ne.isUnit
    intro h2
    have h2' : ((2 : ℕ) : x.K) = 0 := by exact_mod_cast h2
    rw [CharP.cast_eq_zero_iff x.K l] at h2'
    exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2')
end UpperTheory.V.Pa
