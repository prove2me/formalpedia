-- Prove2me | solution 1 for UpperTheory.NonzeroTypeTheory.invariantComplement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:28.058949+00:00
-- url     : https://prove2.me/submissions/257e6959-e52a-4a2d-bb9d-b8cdda62f005

import Definitions.hex_33.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
import Definitions.hex_6e.hex_03.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_MaschkeCompactGroup
import Theorems.hex_20.hex_5d.Thm_UpperTheory_NonzeroTypeTheory_MaschkeCompactGroup_maschke
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.NonzeroTypeTheory
open MaschkeCompactGroup
namespace UpperTheory.NonzeroTypeTheory
theorem _root_.solution : SmoothRepIrreducibleSubcontainingVector := by
  intro K _ _ _ _ m V hs v0 hv0
  classical
  have hbot : (∀ k, ∀ w ∈ (⊥ : Submodule ℂ (Fin m → ℂ)), V k w ∈ (⊥ : Submodule ℂ (Fin m → ℂ))) ∧
      v0 ∉ (⊥ : Submodule ℂ (Fin m → ℂ)) := by
    refine ⟨fun k w hw => ?_, fun h => hv0 ((Submodule.mem_bot ℂ).1 h)⟩
    rw [Submodule.mem_bot] at hw ⊢
    rw [hw, map_zero]
  obtain ⟨U, ⟨hUst, hv0U⟩, hUmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance
    {W : Submodule ℂ (Fin m → ℂ) | (∀ k, ∀ w ∈ W, V k w ∈ W) ∧ v0 ∉ W} ⟨⊥, hbot⟩
  obtain ⟨S, hUS, hSst⟩ := maschke V hs U hUst
  let p := S.projection U hUS.symm
  have hpS : ∀ v, p v ∈ S := fun v => Submodule.projection_apply_mem hUS.symm v
  have hpid : ∀ s ∈ S, p s = s := fun s hs => Submodule.projection_apply_of_mem_left hUS.symm hs
  have hp0 : ∀ v, p v = 0 ↔ v ∈ U := fun v => Submodule.projection_apply_eq_zero_iff hUS.symm
  have hdec : ∀ v, v - p v ∈ U := fun v => Submodule.sub_projection_mem hUS.symm v
  have hpU : ∀ u ∈ U, p u = 0 := fun u hu => (hp0 u).2 hu
  have hpv0 : p v0 ≠ 0 := fun h => hv0U ((hp0 v0).1 h)

  have key : ∀ W : Submodule ℂ (Fin m → ℂ), W ≤ S → (∀ k, ∀ w ∈ W, V k w ∈ W) → W ≠ ⊥ → p v0 ∈ W := by
    intro W hWS hWst hW0
    have hsup : ∀ k, ∀ x ∈ U ⊔ W, V k x ∈ U ⊔ W := by
      intro k x hx
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (hUst k u hu) (hWst k w hw)
    have hmem : v0 ∈ U ⊔ W := by
      by_contra hn
      refine hUmax (U ⊔ W) ⟨hsup, hn⟩ (lt_of_le_of_ne le_sup_left fun heq => hW0 ?_)
      refine eq_bot_iff.2 ((le_inf (le_sup_right.trans heq.ge) hWS).trans (disjoint_iff.1 hUS.disjoint).le)
    obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.1 hmem
    rw [← hsum, map_add, hpU u hu, zero_add, hpid w (hWS hw)]
    exact hw
  refine ⟨S, p, fun h => hpv0 ?_, hSst, fun S' hS'S hS'st => ?_, hpS, hpid, fun k v => ?_, hpv0⟩
  · have := hpS v0
    rw [h, Submodule.mem_bot] at this
    exact this
  · by_cases h0 : S' = ⊥
    · exact Or.inl h0
    right
    have h1 := key S' hS'S hS'st h0
    obtain ⟨T, hST, hTst⟩ := maschke V hs S' hS'st
    have hST0 : S ⊓ T = ⊥ := by
      by_contra hn
      have h2 := key (S ⊓ T) inf_le_left
        (fun k x hx => Submodule.mem_inf.2 ⟨hSst k x (Submodule.mem_inf.1 hx).1, hTst k x (Submodule.mem_inf.1 hx).2⟩) hn
      have h3 : p v0 ∈ S' ⊓ T := Submodule.mem_inf.2 ⟨h1, (Submodule.mem_inf.1 h2).2⟩
      rw [disjoint_iff.1 hST.disjoint, Submodule.mem_bot] at h3
      exact hpv0 h3
    refine le_antisymm hS'S fun s hs => ?_
    have hs' : s ∈ S' ⊔ T := by rw [hST.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.1 hs'
    have htS : t ∈ S := by
      have : t = s - a := by rw [← hat]; abel
      rw [this]
      exact S.sub_mem hs (hS'S ha)
    have ht0 : t = 0 := by
      have : t ∈ S ⊓ T := Submodule.mem_inf.2 ⟨htS, ht⟩
      rwa [hST0, Submodule.mem_bot] at this
    rw [← hat, ht0, add_zero]
    exact ha
  · have hv : V k v = V k (p v) + V k (v - p v) := by
      rw [← map_add]
      congr 1
      abel
    rw [hv, map_add, hpid _ (hSst k _ (hpS v)), hpU _ (hUst k _ (hdec v)), add_zero]
end UpperTheory.NonzeroTypeTheory
