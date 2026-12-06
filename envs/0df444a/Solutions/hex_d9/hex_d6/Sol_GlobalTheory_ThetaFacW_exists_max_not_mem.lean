-- Prove2me | solution 1 for GlobalTheory.ThetaFacW.exists_max_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:42:54.639137+00:00
-- url     : https://prove2.me/submissions/51d1efda-29ce-4185-a62e-79af917066a8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxNotMem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacW
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaFac
namespace GlobalTheory.ThetaFacW
theorem _root_.solution {T : Type*} [AddCommGroup T] [Module ℂ T] (St : Submodule ℂ T → Prop) (D K : Submodule ℂ T)
    (hK : St K) (hKD : K ≤ D)
    (hchain : ∀ c : Set (Submodule ℂ T), c.Nonempty → IsChain (· ≤ ·) c → (∀ N ∈ c, St N) → St (sSup c))
    (hsup : ∀ N₁ N₂, St N₁ → St N₂ → N₁ ≤ D → N₂ ≤ D → St (N₁ ⊔ N₂))
    (hcompl : ∀ N, St N → K ≤ N → N ≤ D → ∃ C, St C ∧ C ≤ D ∧ N ⊔ C = D ∧ N ⊓ C = K)
    (x : T) (hxD : x ∈ D) (hxK : x ∉ K) :
    ∃ N, St N ∧ K ≤ N ∧ N ≤ D ∧ x ∉ N ∧ ∀ N', N ≤ N' → N' ≤ D → St N' → N' = N ∨ N' = D := by
  set S : Set (Submodule ℂ T) := {N | St N ∧ K ≤ N ∧ N ≤ D ∧ x ∉ N} with hS
  have hKS : K ∈ S := ⟨hK, le_rfl, hKD, hxK⟩
  obtain ⟨N, -, hN⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => by
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨hchain c hne hc (fun N hN => (hcS hN).1), (hcS hy).2.1.trans (le_sSup hy),
      sSup_le fun N hN => (hcS hN).2.2.1, fun hx => ?_⟩, fun z hz => le_sSup hz⟩
    obtain ⟨N, hN, hxN⟩ := (Submodule.mem_sSup_of_directed hne hc.directedOn).1 hx
    exact (hcS hN).2.2.2 hxN) K hKS
  obtain ⟨hNSt, hKN, hND, hxN⟩ := hN.prop
  refine ⟨N, hNSt, hKN, hND, hxN, fun N' hNN' hN'D hN'St => ?_⟩
  by_cases e1 : N' = N
  · exact Or.inl e1
  by_cases e2 : N' = D
  · exact Or.inr e2
  exfalso
  have hxN' : x ∈ N' := by
    by_contra hx
    exact e1 (le_antisymm (hN.le_of_ge ⟨hN'St, hKN.trans hNN', hN'D, hx⟩ hNN') hNN')
  obtain ⟨C, hCSt, hCD, hsupC, hinfC⟩ := hcompl N' hN'St (hKN.trans hNN') hN'D
  have hCN : ¬ C ≤ N := fun h => e2 (by rw [← hsupC, sup_eq_left.2 (h.trans hNN')])
  have hxNC : x ∈ N ⊔ C := by
    by_contra hx
    have := hN.le_of_ge ⟨hsup N C hNSt hCSt hND hCD, hKN.trans le_sup_left, sup_le hND hCD, hx⟩ le_sup_left
    exact hCN (le_sup_right.trans this)
  have : x ∈ (N ⊔ C) ⊓ N' := ⟨hxNC, hxN'⟩
  rw [sup_inf_assoc_of_le C hNN', inf_comm, hinfC, sup_eq_left.2 hKN] at this
  exact hxN this
end GlobalTheory.ThetaFacW
