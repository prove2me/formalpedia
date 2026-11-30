-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.stab_den_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:26:02.984572+00:00
-- url     : https://prove2.me/submissions/df1c9d08-c4a9-4837-9daa-440552ef2c5e

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
import Theorems.hex_0e.hex_d6.Thm_UpperTheory_V_Z_Sym_Glob_stab_cv_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
section Local
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ : K}
end Local
variable {F : Type} [Field F] [NumberField F] {Δ : F}
private theorem exists_integer_mul_mem_adicCompletionIntegers (v : Pl F) (c : Kv v) :
    ∃ N : 𝓞 F, N ≠ 0 ∧ cv v (N : F) * c ∈ v.adicCompletionIntegers F := by
  have ho : IsOpen ((fun y => y - c) ⁻¹' (v.adicCompletionIntegers F : Set (Kv v))) :=
    (Valued.isOpen_valuationSubring (Kv v)).preimage (continuous_sub_right c)
  obtain ⟨f, hf⟩ := (HeightOneSpectrum.denseRange_algebraMap F v).exists_mem_open ho
    ⟨c, by
      show c - c ∈ v.adicCompletionIntegers F
      rw [sub_self]
      exact zero_mem _⟩
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (𝓞 F) f
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0
  have hsf : (s : F) * f = r := by
    rw [← hrs]
    show (s : F) * ((r : F) / (s : F)) = r
    field_simp
  refine ⟨s, hs0, ?_⟩
  have hf' : cv v f - c ∈ v.adicCompletionIntegers F := hf
  have e : cv v (s : F) * c = cv v (r : F) - cv v (s : F) * (cv v f - c) := by
    rw [← hsf, map_mul]
    ring
  rw [e]
  exact sub_mem (stab_cv_mem v r) (mul_mem (stab_cv_mem v s) hf')
end UpperTheory.V.Z.Sym.Glob
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (v : Pl F) {d : Kv v} (x : Lsq (Kv v) d) :
    ∃ N : 𝓞 F, N ≠ 0 ∧ IsIntegral (Ov v) (cv v (N : F) • x) := by
  obtain ⟨N1, hN1, h1⟩ := exists_integer_mul_mem_adicCompletionIntegers v (2 * x.re)
  obtain ⟨N2, hN2, h2⟩ := exists_integer_mul_mem_adicCompletionIntegers v (x.re * x.re - d * x.im * x.im)
  refine ⟨N1 * N2, mul_ne_zero hN1 hN2, ?_⟩
  have ha : cv v ((N1 * N2 : 𝓞 F) : F) = cv v (N1 : F) * cv v (N2 : F) := by
    have e : ((N1 * N2 : 𝓞 F) : F) = (N1 : F) * (N2 : F) := map_mul (algebraMap (𝓞 F) F) N1 N2
    rw [e, map_mul]
  have ht : cv v ((N1 * N2 : 𝓞 F) : F) * (2 * x.re) ∈ v.adicCompletionIntegers F := by
    rw [ha, mul_comm (cv v (N1 : F)), mul_assoc]
    exact mul_mem (stab_cv_mem v N2) h1
  have hn : cv v ((N1 * N2 : 𝓞 F) : F) ^ 2 * (x.re * x.re - d * x.im * x.im) ∈ v.adicCompletionIntegers F := by
    have e : cv v ((N1 * N2 : 𝓞 F) : F) ^ 2 * (x.re * x.re - d * x.im * x.im) =
        (cv v (N1 : F) ^ 2 * cv v (N2 : F)) * (cv v (N2 : F) * (x.re * x.re - d * x.im * x.im)) := by
      rw [ha]
      ring
    rw [e]
    exact mul_mem (mul_mem (pow_mem (stab_cv_mem v N1) 2) (stab_cv_mem v N2)) h2
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (⟨_, ht⟩ : Ov v) * Polynomial.X + Polynomial.C (⟨_, hn⟩ : Ov v), ?_, ?_⟩
  · monicity!
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hre : ∀ r : Ov v, (algebraMap (Ov v) (Lsq (Kv v) d) r).re = r := fun r => rfl
    have him : ∀ r : Ov v, (algebraMap (Ov v) (Lsq (Kv v) d) r).im = 0 := fun r => rfl
    apply QuadraticAlgebra.ext
    · simp only [pow_two, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, hre, him,
        QuadraticAlgebra.re_zero]
      ring
    · simp only [pow_two, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, hre, him,
        QuadraticAlgebra.im_zero]
      ring
end UpperTheory.V.Z.Sym.Glob
