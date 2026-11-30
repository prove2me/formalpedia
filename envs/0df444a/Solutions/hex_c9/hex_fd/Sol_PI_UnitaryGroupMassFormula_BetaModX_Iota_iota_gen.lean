-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.Iota.iota_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:14:32.51251+00:00
-- url     : https://prove2.me/submissions/d25e2ac7-f6c1-4813-a70e-e6e271c37472

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
import Theorems.hex_4c.hex_be.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_exists_smul_mem
import Theorems.hex_fc.hex_83.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_riesz
import Theorems.hex_18.hex_74.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_exists_retract
import Theorems.hex_9c.hex_8f.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_herm___8161bf872ebb
import Theorems.hex_85.hex_94.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_Iota_mem_orth___d98573633546
import Theorems.hex_e7.hex_af.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_glob_div
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX PI.UnitaryGroupMassFormula.BetaModX.Iota
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaModX.Iota
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E Λ)
    (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (g : ℕ) (hg : g ≠ 0) {T T' : E} (F : LFlag S r T) (F' : LFlag S r T')
    (hfix : IsFixedConv Λ g F) (hadm : IsAdmissible Λ g F F') (w : S.V) (hw : w ∈ Lrep Λ F') :
    ∃ l ∈ Lrep Λ F, l - w ∈ NgX Λ g F F' := by
  obtain ⟨hwΛ, hwo⟩ := hw
  have hgE : ((g : 𝓞 E) : E) ≠ 0 := by
    have : ((g : 𝓞 E) : E) = (g : E) := map_natCast _ g
    rw [this]; exact Nat.cast_ne_zero.mpr hg
  obtain ⟨ρ, hρX, hρid⟩ := exists_retract Λ hL.fg (Xsp F)
  let f : Λ →ₗ[𝓞 E] E := LinearMap.mulLeft (𝓞 E) (((g : 𝓞 E) : E)⁻¹) ∘ₗ
    (S.hT w).restrictScalars (𝓞 E) ∘ₗ Λ.subtype ∘ₗ ρ
  have hf : ∀ y, f y = (((g : 𝓞 E) : E))⁻¹ * S.hT w (ρ y : S.V) := fun y => rfl
  obtain ⟨m, hm⟩ := riesz S.hT S.herm S.nondeg Λ hL.fg hL.span_eq_top f
  have hfint : ∀ y : Λ, ∃ o : 𝓞 E, f y = algebraMap (𝓞 E) E o := by
    intro y
    have hd := glob_div Λ hU g hg F F' hfix hadm w hwΛ hwo (ρ y : S.V) (ρ y).2 (hρX y)
    obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.1 hd
    refine ⟨o, ?_⟩
    rw [hf, ← ho, Algebra.smul_def, mul_comm, mul_assoc, mul_inv_cancel₀ hgE, mul_one]
  have hmΛ : m ∈ Λ := by
    have hU' : Formalism.HermitianLatticesTheory.dual S.hT Λ = Λ := hU
    rw [← hU', Formalism.HermitianLatticesTheory.dualBasic_mem_dual]
    intro y hy
    obtain ⟨o, ho⟩ := hfint ⟨y, hy⟩
    rw [herm'', hm y hy, ho, Submodule.mem_one]
    exact ⟨⟨star (algebraMap (𝓞 E) E o), o.isIntegral_coe.map (starRingEnd E).toIntAlgHom⟩, rfl⟩
  refine ⟨w - (g : 𝓞 E) • m, ⟨Λ.sub_mem hwΛ (Λ.smul_mem _ hmΛ), ?_⟩, ?_⟩
  · show w - (g : 𝓞 E) • m ∈ orth S (Xsp F)
    rw [mem_orth'']
    intro x hx
    obtain ⟨d, hd0, hdx⟩ := exists_smul_mem Λ hL.span_eq_top x
    have hdX : d • x ∈ Xsp F := by
      rw [← algebraMap_smul E d x]; exact (Xsp F).smul_mem _ hx
    have hρd : ρ ⟨d • x, hdx⟩ = ⟨d • x, hdx⟩ := hρid _ hdX
    have hval : S.hT (d • x) (w - (g : 𝓞 E) • m) = 0 := by
      have hmx := hm (d • x) hdx
      rw [hf, hρd] at hmx
      rw [map_sub, ← algebraMap_smul E (g : 𝓞 E) m, LinearMap.map_smul, herm'' m, hmx, smul_eq_mul,
        star_mul, ← herm'', star_inv₀]
      have hst : star (((g : 𝓞 E) : E)) = ((g : 𝓞 E) : E) := by
        rw [show ((g : 𝓞 E) : E) = (g : E) from map_natCast _ g, star_natCast]
      rw [hst]
      field_simp
      ring
    rw [← algebraMap_smul E d x, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at hval
    have hd0' : (starRingEnd E) (algebraMap (𝓞 E) E d) ≠ 0 := by
      rw [map_ne_zero]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hd0
    exact (mul_eq_zero.1 hval).resolve_left hd0'
  · have hgm : (g : 𝓞 E) • m ∈ Ideal.span {(g : 𝓞 E)} • Λ :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hmΛ
    have : w - (g : 𝓞 E) • m - w = -((g : 𝓞 E) • m) := by abel
    rw [this]
    exact Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hgm))
end PI.UnitaryGroupMassFormula.BetaModX.Iota
