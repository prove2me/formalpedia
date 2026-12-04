-- Prove2me | solution 1 for Formalism.L2.Ker.qe_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:28:17.043241+00:00
-- url     : https://prove2.me/submissions/8fee80a2-997a-4f0f-9989-4c4938cd6ff4

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_c8.hex_12.Thm_Formalism_L2_Ker_qe_denom
import Theorems.hex_b1.hex_13.Thm_Formalism_L2_Ker_qe_strip
import Theorems.hex_91.hex_45.Thm_Formalism_L2_Ker_qe_sup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_f5.Thm_Formalism_UG_P_adelstab_algebraMap_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (y : (AfE F E)ˣ) (y₀ : RInt F E) (hy : (y₀ : AfE F E) = (y : AfE F E)) (q : 𝓞 E)
    (hq : q ∈ P.asIdeal) (hq2 : q ∉ P.asIdeal ^ 2) (h1 : y₀ - toRInt F E q ∈ (P.asIdeal ^ 2).map (toRInt F E))
    (h2 : ∀ P' : HeightOneSpectrum (𝓞 E), P' ≠ P → y₀ - 1 ∈ P'.asIdeal.map (toRInt F E)) :
    P.asIdeal.map (toRInt F E) ≤ Ideal.span {y₀} := by
  have hy0 : y₀ ∈ Ideal.span {y₀} := Ideal.mem_span_singleton_self _
  have hK : ∀ P' : HeightOneSpectrum (𝓞 E), P' ≠ P → P'.asIdeal.map (toRInt F E) ⊔ Ideal.span {y₀} = ⊤ := by
    intro P' hP'
    rw [Ideal.eq_top_iff_one]
    have e : (1 : RInt F E) = -(y₀ - 1) + y₀ := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (neg_mem (h2 P' hP'))) (Ideal.mem_sup_right hy0)
  have hB : P.asIdeal.map (toRInt F E) ≤ Ideal.span {y₀} ⊔ (P.asIdeal ^ 2).map (toRInt F E) := by
    conv_lhs => rw [← qe_sup P q hq hq2]
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have e : toRInt F E q = y₀ - (y₀ - toRInt F E q) := by ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left hy0) (Ideal.mem_sup_right h1)
  obtain ⟨D, hD0, hD⟩ := qe_denom y y₀ hy
  have hI : Ideal.span {algebraMap (𝓞 F) (𝓞 E) D} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    intro h
    apply adelstab_algebraMap_ne_zero (E := E) D hD0
    rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, h, map_zero]
  obtain ⟨n, hn⟩ := qe_strip P _ hK _ hI 0 (by
    rw [pow_zero, one_mul, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]; exact hD)
  have hdesc : ∀ n : ℕ, (P.asIdeal ^ (n + 1)).map (toRInt F E) ≤ Ideal.span {y₀} → P.asIdeal.map (toRInt F E) ≤ Ideal.span {y₀} := by
    intro n
    induction n with
    | zero => intro h; rwa [zero_add, pow_one] at h
    | succ n ih =>
      intro h
      apply ih
      rw [pow_succ, Ideal.map_mul]
      refine (Ideal.mul_mono_right hB).trans ?_
      rw [Ideal.mul_sup]
      refine sup_le Ideal.mul_le_right ?_
      rw [← Ideal.map_mul, ← pow_add]
      exact h
  exact hdesc n ((Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ n))).trans hn)
end Formalism.L2.Ker
