-- Prove2me | solution 1 for GroundTheory.ProfCoh.CompactGroupDualityHypotheses.surjective_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T23:58:29.258805+00:00
-- url     : https://prove2.me/submissions/0d1696e8-fd10-4695-a8cd-74b783256b13

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_7e.hex_e7.Thm_P2M_GroundTheory_ProfCoh_compactRes_exact__7ed8b9600ea3
import Theorems.hex_6b.hex_6d.Thm_GroundTheory_ProfCoh_neg_neg_one_pow_zsmul_zsmul
import Theorems.hex_56.hex_74.Thm_P2M_GroundTheory_ProfCoh_compactDualityMap___2506bdc7a576
import Theorems.hex_b6.hex_ac.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_finite_D
import Theorems.hex_e7.hex_b9.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_nsmul_D
import Theorems.hex_5a.hex_98.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_exists_devissage
import Theorems.hex_56.hex_4c.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_injective_succ
import Theorems.hex_0b.hex_6d.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_exists_devissage
import Theorems.hex_95.hex_2b.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_finite_D
import Theorems.hex_40.hex_50.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_nsmul_D
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_comp
import Theorems.hex_94.hex_e8.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_zero
import Theorems.hex_69.hex_ea.Thm_GroundTheory_ProfCoh_compactDualityMap_cohomologyMap
import Theorems.hex_90.hex_6d.Thm_GroundTheory_ProfCoh_dualMap_comp
import Theorems.hex_12.hex_9a.Thm_GroundTheory_ProfCoh_dualShortComplex_shortExact
import Theorems.hex_01.hex_4a.Thm_GroundTheory_ProfCoh_nsmul_compactCohomologyRes_eq_zero
import Theorems.hex_4a.hex_da.Thm_GroundTheory_ProfCoh_nsmul_dualRep_eq_zero
import Theorems.hex_c6.hex_9f.Thm_GroundTheory_ProfCoh_zmod_exists_comp_eq_of_ker_le
import Theorems.hex_cd.hex_78.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__bae5173fa4e3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
open GroundTheory.ProfCoh.CompactGroupDualityHypotheses
variable (H : CompactGroupDualityHypotheses φ n D t U₀)
variable {r s : ℕ} (h₁ : r + 1 + s = 3) (h₀ : r + (s + 1) = 3)
include H
namespace GroundTheory.ProfCoh.CompactGroupDualityHypotheses
theorem _root_.solution
    (ih : ∀ (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M], (∀ m : M, n • m = 0) →
      Function.Bijective (compactDualityMap φ D h₀ t M))
    (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, n • m = 0) :
    Function.Surjective (compactDualityMap φ D h₁ t M) := by
  have := H.finite_D
  obtain ⟨I, Q, _, _, _, _, i, p, w, hS, hnI, hnQ, hI⟩ := H.exists_devissage M hM
  let S := ShortComplex.mk i p w
  have hT : (dualShortComplex D S).ShortExact :=
    dualShortComplex_shortExact H.nonempty_addEquiv hS hnI
  intro l
  obtain ⟨v, hv⟩ := (hI h₁).2 (l.comp (compactCohomologyResMap φ (dualMap D i) s).hom.toAddMonoidHom)
  have hpv : (cohomologyMap p (r + 1)).hom v = 0 := by
    apply (injective_iff_map_eq_zero _).1 (H.injective_succ h₁ h₀ ih Q hnQ)
    ext y
    rw [compactDualityMap_cohomologyMap φ D h₁ t p v y, hv]
    change l ((compactCohomologyResMap φ (dualMap D p) s ≫
      compactCohomologyResMap φ (dualMap D i) s).hom y) = 0
    rw [← compactCohomologyResMap_comp, ← dualMap_comp, w, dualMap_zero,
      compactCohomologyResMap_zero]
    exact map_zero l
  obtain ⟨x', hx'⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₂ hS (r + 1)) v hpv
  set ν := l - compactDualityMap φ D h₁ t M x' with hν
  have hker : ((compactδRes φ hT s).hom.toAddMonoidHom).ker ≤ ν.ker := by
    intro y hy
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 (compactRes_exact₃ φ hT s) y hy
    rw [AddMonoidHom.mem_ker, ← hz, hν, AddMonoidHom.sub_apply, sub_eq_zero]
    change l ((compactCohomologyResMap φ (dualMap D i) s).hom z) =
      compactDualityMap φ D h₁ t M x' ((compactCohomologyResMap φ (dualMap D i) s).hom z)
    rw [← compactDualityMap_cohomologyMap φ D h₁ t i x' z]
    change _ = compactDualityMap φ D h₁ t I ((cohomologyMap S.f (r + 1)).hom x') z
    rw [hx', hv]
    rfl
  obtain ⟨ψ, hψ⟩ := zmod_exists_comp_eq_of_ker_le
    (nsmul_compactCohomologyRes_eq_zero φ (nsmul_dualRep_eq_zero H.nsmul_D) (s + 1)) _ _ hker
  obtain ⟨q, hq⟩ := (ih Q hnQ).2 ψ
  refine ⟨x' + (-(-1 : ℤ) ^ s) • (δ hS r (r + 1) rfl).hom q, ?_⟩
  ext y
  have e := compactDualityMap_δ φ D t hS hT h₁ h₀ q y
  change compactDualityMap φ D h₁ t M ((δ hS r (r + 1) rfl).hom q) y = _ at e
  have hψy : ψ ((compactδRes φ hT s).hom y) = ν y := congrArg (fun f => f y) hψ
  rw [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, e, hq,
    neg_neg_one_pow_zsmul_zsmul]
  change _ + ψ ((compactδRes φ hT s).hom y) = l y
  rw [hψy, hν, AddMonoidHom.sub_apply, add_sub_cancel]
end GroundTheory.ProfCoh.CompactGroupDualityHypotheses
