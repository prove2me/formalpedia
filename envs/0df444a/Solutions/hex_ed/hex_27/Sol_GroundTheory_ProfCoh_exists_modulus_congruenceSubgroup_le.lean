-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_modulus_congruenceSubgroup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:02.717489+00:00
-- url     : https://prove2.me/submissions/f38e629d-2324-48c7-b833-ce88a2262979

import Mathlib
import Definitions.hex_9e.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSDefs
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Theorems.hex_e2.hex_44.Thm_GroundTheory_ProfCoh_finiteProj_prod_finiteEmbedding
import Theorems.hex_81.hex_69.Thm_GroundTheory_ProfCoh_infiniteProj_prod_finiteEmbedding
import Theorems.hex_2a.hex_ed.Thm_GroundTheory_Global_Modulus_mem_congruenceSubgroup
import Theorems.hex_5f.hex_73.Thm_GroundTheory_Global_exists_unitsLevel_subset
import Theorems.hex_2c.hex_f8.Thm_GroundTheory_Global_finprod_asIdeal_pow_ne_bot
import Theorems.hex_e8.hex_6a.Thm_GroundTheory_Global_isOpen_range_powMonoidHom_adicCompletion
import Theorems.hex_b2.hex_58.Thm_GroundTheory_Global_multiplicity_finprod_asIdeal_pow_eq
import Theorems.hex_6f.hex_51.Thm_GroundTheory_Global_unitsLevel_antitone
import Theorems.hex_e1.hex_e6.Thm_GroundTheory_ProfCoh_mem_unitsOutside
import Theorems.hex_9e.hex_1c.Thm_GroundTheory_ProfCoh_mem_unitsOutsidePos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Global.SemiLocal Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
namespace GroundTheory.ProfCoh
theorem _root_.solution (hS : S.Finite) {n : ℕ} (hn : n ≠ 0) :
    ∃ 𝔪 : Modulus K, (∀ v ∉ S, 𝔪.exponent v = 0) ∧
      𝔪.congruenceSubgroup ≤ (powMonoidHom n : IdeleGroup K →* IdeleGroup K).range ⊔ unitsOutsidePos S := by
  classical
  have hk : ∀ v : HeightOneSpectrum (𝓞 K), ∃ k : ℕ, (unitsLevel (K := K) v k : Set (v.adicCompletion K)ˣ) ⊆
      ((powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range : Set (v.adicCompletion K)ˣ) := fun v ↦ by
    obtain ⟨k, -, hk⟩ := exists_unitsLevel_subset v
      ((isOpen_range_powMonoidHom_adicCompletion v hn).mem_nhds (one_mem _))
    exact ⟨k, hk⟩
  choose k hk using hk
  let a : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ if v ∈ S then k v else 0
  have ha : (support a).Finite := hS.subset fun v hv ↦ by
    by_contra h
    exact hv (if_neg h)
  let 𝔪 : Modulus K := ⟨∏ᶠ w, w.asIdeal ^ a w, finprod_asIdeal_pow_ne_bot a, Set.univ⟩
  have hexp : ∀ v, 𝔪.exponent v = a v := fun v ↦ multiplicity_finprod_asIdeal_pow_eq ha v
  refine ⟨𝔪, fun v hv ↦ by rw [hexp]; exact if_neg hv, fun x hx ↦ ?_⟩
  obtain ⟨hf, hr⟩ := (Modulus.mem_congruenceSubgroup _).1 hx
  set T := hS.toFinset
  set p : IdeleGroup K := ∏ u ∈ T, finiteEmbedding u (finiteProj u x) with hp
  have hpP : p ∈ (powMonoidHom n : IdeleGroup K →* IdeleGroup K).range := by
    refine Subgroup.prod_mem _ fun u hu ↦ ?_
    have hu' : u ∈ S := hS.mem_toFinset.1 hu
    have hmem := hf u
    rw [hexp u, show a u = k u from if_pos hu'] at hmem
    obtain ⟨z, hz⟩ := hk u hmem
    exact ⟨finiteEmbedding u z, by rw [powMonoidHom_apply, ← map_pow, ← powMonoidHom_apply, hz]⟩
  have hrest : p⁻¹ * x ∈ unitsOutsidePos S := by
    refine mem_unitsOutsidePos.2 ⟨mem_unitsOutside.2 ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩, fun w ↦ ?_⟩
    · rw [map_mul, map_inv, hp, finiteProj_prod_finiteEmbedding, if_pos (hS.mem_toFinset.2 hv),
        inv_mul_cancel]
    · rw [map_mul, map_inv, hp, finiteProj_prod_finiteEmbedding,
        if_neg (fun h ↦ hv (hS.mem_toFinset.1 h)), inv_one, one_mul]
      exact unitsLevel_antitone v (Nat.zero_le _) (hf v)
    · rw [map_mul, map_inv, hp, infiniteProj_prod_finiteEmbedding, inv_one, one_mul]
      exact hr w (Set.mem_univ _)
  have : x = p * (p⁻¹ * x) := by group
  rw [this]
  exact Subgroup.mul_mem_sup hpP hrest
end GroundTheory.ProfCoh
