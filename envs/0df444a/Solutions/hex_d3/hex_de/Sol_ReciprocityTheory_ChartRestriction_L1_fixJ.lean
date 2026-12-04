-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.fixJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:00:07.675674+00:00
-- url     : https://prove2.me/submissions/c3c06fab-52cc-42bf-b41f-b92621d48743

import Mathlib
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Definitions.hex_14.hex_6b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGBasic
import Definitions.hex_48.hex_bf.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModChebOm
import Definitions.hex_32.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModSepInt
import Definitions.hex_0f.hex_bf.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFrobCong
import Definitions.hex_44.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_IsIntegralOfRoot
import Definitions.hex_15.hex_98.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFixJ
import Theorems.hex_6e.hex_02.Thm_ReciprocityTheory_ChartRestriction_L1_fixJ_nonunits_add
import Theorems.hex_62.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_mem_fixJRoots
import Theorems.hex_5a.hex_12.Thm_ReciprocityTheory_ChartRestriction_L1_map_mem_fixJRoots
import Theorems.hex_e6.hex_e5.Thm_ReciprocityTheory_ChartRestriction_L1_isIntegral_of_mem_fixJRoots
import Theorems.hex_9c.hex_dd.Thm_ReciprocityTheory_ChartRestriction_L1_fixJStab_normal
import Theorems.hex_6a.hex_08.Thm_ReciprocityTheory_ChartRestriction_L1_fixJStab_isOpen
import Theorems.hex_6d.hex_57.Thm_ReciprocityTheory_ChartRestriction_L1_fixJ_ker_isOpen
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_e4.hex_bb.Thm_ReciprocityTheory_ChartRestriction_L1_cm1
import Theorems.hex_75.hex_8b.Thm_ReciprocityTheory_ChartRestriction_L1_exists_Om
import Theorems.hex_78.hex_16.Thm_ReciprocityTheory_ChartRestriction_L1_finite_places
import Theorems.hex_91.hex_5e.Thm_ReciprocityTheory_ChartRestriction_L1_frobCong
import Theorems.hex_94.hex_97.Thm_ReciprocityTheory_ChartRestriction_L1_inertiaEl_mem_hilbert
import Theorems.hex_91.hex_b1.Thm_ReciprocityTheory_ChartRestriction_L1_mem_of_isIntegral
import Theorems.hex_a2.hex_9f.Thm_ReciprocityTheory_ChartRestriction_L1_sepInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (hH : _root_.Neutral.HilbertClassField.Statement) (hC : ChebOmSt)
    {d : ℕ} {L : PeriodPair} (hsf : Squarefree d) (hd : d % 4 = 3) (hL : HasCMBy d L)
    (x : Om d) (hx : (x : ℂ) = jInv L) (σ : Om d ≃ₐ[KQ d] Om d) (hσ : σ ∈ hilbertSubgroup (KQ d) (Om d)) :
    σ x = x := by
  obtain ⟨art, -, hker, hfrob⟩ := hH (KQ d) (Om d)
  have hxi : IsIntegral ℤ x := by
    obtain ⟨y, hy, hyi⟩ := exists_Om d (cm1 d L hsf hd hL)
    have : y = x := Subtype.ext (hy.trans hx.symm)
    rwa [this] at hyi
  obtain ⟨P, hP, hPx⟩ := hxi
  have hxs : x ∈ fixJRoots (Ω := Om d) P := by
    rw [mem_fixJRoots hP]
    rwa [show algebraMap ℤ (Om d) = Int.castRingHom (Om d) from RingHom.ext_int _ _] at hPx
  obtain ⟨n, hn0, hn⟩ := sepInt (fixJRoots (Ω := Om d) P) (fun r hr => isIntegral_of_mem_fixJRoots hP hr)
  set S : Set (HeightOneSpectrum (𝓞 (KQ d))) := {v | (n : 𝓞 (KQ d)) ∈ v.asIdeal} with hS
  have hSfin : S.Finite := finite_places (KQ d) hn0

  have key : ∀ (A : ValuationSubring (Om d)) (v : HeightOneSpectrum (𝓞 (KQ d))), LiesAbove A v → v ∉ S →
      ∀ r ∈ fixJRoots (Ω := Om d) P, ∀ r' ∈ fixJRoots (Ω := Om d) P, r - r' ∈ A.nonunits → r = r' := by
    intro A v hA hv r hr r' hr' h
    by_contra hne
    have h1 := hn r hr r' hr' hne A h
    apply hv
    rw [hS, Set.mem_ofPred_eq, ← hA]
    simpa using h1
  set H : Subgroup (Om d ≃ₐ[KQ d] Om d) := art.ker ⊓ fixJStab (KQ d) (Om d) P with hH
  have := fixJStab_normal (E := KQ d) (Ω := Om d) hP
  have hHn : H.Normal := inferInstance
  have hHo : IsOpen (H : Set (Om d ≃ₐ[KQ d] Om d)) := by
    rw [hH, Subgroup.coe_inf]
    exact (fixJ_ker_isOpen _ _ art hker).inter fixJStab_isOpen
  obtain ⟨A, v, φ, hA, hv, hp, hφ, hσφ⟩ := hC (KQ d) (Om d) S hSfin H hHn hHo (by
    intro A v hA hv g hg
    refine ⟨by rw [hker]; exact inertiaEl_mem_hilbert hg, fun r hr => ?_⟩
    exact key A v hA hv _ (map_mem_fixJRoots hP g hr) _ hr
      (hg.2 r (mem_of_isIntegral A (isIntegral_of_mem_fixJRoots hP hr)))) σ
  have hσ1 : art σ = 1 := by rw [← MonoidHom.mem_ker, hker]; exact hσ
  have hφ1 : art φ = 1 := by
    have : σ⁻¹ * φ ∈ art.ker := hσφ.1
    rw [MonoidHom.mem_ker, map_mul, map_inv, hσ1, inv_one, one_mul] at this
    exact this
  have hcl := hfrob v A φ hA hφ
  rw [hφ1] at hcl
  have h1 := frobCong hsf hd hL x hx A v hA hp hcl.symm
  have h2 := hφ.2 x (mem_of_isIntegral A (isIntegral_of_mem_fixJRoots hP hxs))
  have h3 : φ x - x ∈ A.nonunits := by
    have := fixJ_nonunits_add A h2 h1
    simpa using this
  have h4 : φ x = x := key A v hA hv _ (map_mem_fixJRoots hP φ hxs) _ hxs h3
  have h5 := hσφ.2 x hxs
  rw [AlgEquiv.mul_apply, h4] at h5
  calc σ x = σ (σ⁻¹ x) := by rw [h5]
    _ = x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
end ReciprocityTheory.ChartRestriction.L1
