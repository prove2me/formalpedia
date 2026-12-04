-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DefLatBC.exists_dual_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:57:21.455526+00:00
-- url     : https://prove2.me/submissions/01328134-dec1-4eed-9fb1-cdd96d5594e8

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K']
namespace GlobalTheory.Mem.R3.DefLatBC
theorem _root_.solution [NumberField K] [NumberField K'] (φ : K →+* K') :
    ∃ (m : ℕ) (b : Fin m → 𝓞 K') (F : Fin m → K' →+ K), (∀ i a x, F i (φ a * x) = a * F i x) ∧
      (∀ i (a : 𝓞 K'), ∃ r : 𝓞 K, F i (algebraMap (𝓞 K') K' a) = algebraMap (𝓞 K) K r) ∧
      ∀ x, x = ∑ i, algebraMap (𝓞 K') K' (b i) * φ (F i x) := by
  letI : Algebra K K' := φ.toAlgebra
  haveI : Module.FinitePresentation (𝓞 K) (𝓞 K') := Module.finitePresentation_of_finite _ _
  haveI : Module.Projective (𝓞 K) (𝓞 K') := Module.Flat.projective_of_finitePresentation
  obtain ⟨m, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective (𝓞 K) (𝓞 K')
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 K') (nonZeroDivisors (𝓞 K))) K' :=
    IsIntegralClosure.isLocalization (𝓞 K) K K' (𝓞 K')
  have hbc : IsBaseChange K (IsScalarTower.toAlgHom (𝓞 K) (𝓞 K') K').toLinearMap :=
    IsLocalizedModule.isBaseChange (nonZeroDivisors (𝓞 K)) K _
  let F : Fin m → K' →ₗ[K] K := fun i =>
    hbc.lift ((Algebra.linearMap (𝓞 K) K) ∘ₗ (LinearMap.proj i) ∘ₗ g)
  have hF : ∀ i (a : 𝓞 K'), F i (algebraMap (𝓞 K') K' a) = algebraMap (𝓞 K) K (g a i) := fun i a =>
    hbc.lift_eq _ a
  refine ⟨m, fun i => f (Pi.single i 1), fun i => (F i).toAddMonoidHom, fun i a x => ?_, fun i a => ⟨_, hF i a⟩, ?_⟩
  · exact (F i).map_smul a x
  · intro x
    induction x using hbc.inductionOn with
    | zero => simp
    | tmul a =>
      have h1 : a = ∑ i, g a i • f (Pi.single i 1) := by
        conv_lhs => rw [← LinearMap.id_apply (R := 𝓞 K) a, ← hfg, LinearMap.comp_apply, pi_eq_sum_univ' (g a), map_sum]
        simp only [map_smul]
      have h2 : ∀ i, (F i).toAddMonoidHom ((IsScalarTower.toAlgHom (𝓞 K) (𝓞 K') K').toLinearMap a) =
          algebraMap (𝓞 K) K (g a i) := fun i => hF i a
      simp only [h2]
      change algebraMap (𝓞 K') K' a = _
      conv_lhs => rw [h1, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, mul_comm, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply (𝓞 K) K K']
      rfl
    | smul s x hx =>
      have h2 : ∀ i, (F i).toAddMonoidHom (s • x) = s * (F i).toAddMonoidHom x := fun i => (F i).map_smul s x
      simp only [h2]
      conv_lhs => rw [hx]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      change φ s * _ = _
      ring
    | add x y hx hy =>
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      rw [← hx, ← hy]
end GlobalTheory.Mem.R3.DefLatBC
