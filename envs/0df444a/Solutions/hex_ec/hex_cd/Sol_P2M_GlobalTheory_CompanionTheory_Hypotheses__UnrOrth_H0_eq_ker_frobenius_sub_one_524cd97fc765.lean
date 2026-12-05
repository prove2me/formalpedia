-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_H0_eq_ker_frobenius_sub_one_524cd97fc765
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:05.578086+00:00
-- url     : https://prove2.me/submissions/f0da8580-72cf-4a85-8ceb-bace59b2927f

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_5a.hex_fa.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_top_of_gen_b264b40947f2
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  {I : Subgroup D} {φ : D} {rho : Representation R D M}
theorem solution (hc : ContAction rho) (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hI : ∀ σ ∈ I, rho σ = 1) : H0 rho = LinearMap.ker (rho φ - 1) := by
  ext m
  rw [mem_riemannRochSpace_iff_regularAt_everywhere, LinearMap.mem_ker]
  constructor
  · intro h
    simp [h φ]
  · intro h g
    have hφ : rho φ m = m := by simpa [sub_eq_zero] using h
    have hfix : ∀ a, rho a m = m → rho a⁻¹ m = m := fun a ha => by
      conv_lhs => rw [← ha]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    let S : Subgroup D :=
      { carrier := {g | rho g m = m}
        mul_mem' := fun {a b} ha hb => by
          have ha' : rho a m = m := ha
          have hb' : rho b m = m := hb
          show rho (a * b) m = m
          rw [map_mul, Module.End.mul_apply, hb', ha']
        one_mem' := by
          show rho 1 m = m
          simp
        inv_mem' := fun {a} ha => hfix a ha }
    have hcl : IsClosed (S : Set D) :=
      isClosed_eq (hc.comp (continuous_id.prodMk continuous_const)) continuous_const
    have hS : S = ⊤ := eq_top_of_gen hgen S hcl hφ fun σ hσ => by
      show rho σ m = m
      simp [hI σ hσ]
    have : g ∈ S := hS ▸ Subgroup.mem_top g
    exact this
