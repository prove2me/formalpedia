-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.exists_normal_pModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:07:04.473388+00:00
-- url     : https://prove2.me/submissions/41ef4bca-1f84-4a9d-9a79-f345b4c1dfa6

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_fa.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_map_adjoin_mem
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_exists_isCtrOf
import Theorems.hex_dc.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_inChart_down
import Theorems.hex_9b.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_exists_mul_mem
import Theorems.hex_5f.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_mem_ctrSet
import Theorems.hex_65.hex_1c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__e6d71ae70af4
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_inChart_parts
import Theorems.hex_b5.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_chRing_le
import Theorems.hex_b4.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_mem_ctrSet
import Theorems.hex_73.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_nonempty_pModel_of_chart
import Theorems.hex_cd.hex_4b.Thm_GlobalTheory_T_existsUnique_dominating_map
import Theorems.hex_1e.hex_31.Thm_SheetDecomposition_regular_function_chart_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {Ω : Type} [Field Ω]
variable {κ κ₁ κ₂ κ₃ : Type} {s : κ → Ω} {u₁ : κ₁ → Ω} {u₂ : κ₂ → Ω} {u₃ : κ₃ → Ω}
  {π₁ : κ → κ₁} {π₂ : κ → κ₂} {π₃ : κ → κ₃}
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution [Finite κ] [Finite κ₃] (hs : ∀ c, s c = u₁ (π₁ c) * u₂ (π₂ c) * u₃ (π₃ c))
    (ho : ∀ c₁ c₂ c₃, ∃ c, π₁ c = c₁ ∧ π₂ c = c₂ ∧ π₃ c = c₃) (M : PModel ℤ u₃) (hN : Flat.NormalCpt M.ξ)
    (h₁ : ∀ p : Cpt M.ξ, ∃ d, InChart M.ξ u₁ d p) (h₂ : ∀ p : Cpt M.ξ, ∃ d, InChart M.ξ u₂ d p) :
    ∃ N : PModel ℤ s, Flat.NormalCpt N.ξ := by

  let p₀ : Cpt M.ξ := ⟨genPt M.ξ, specializes_rfl⟩
  obtain ⟨d₁, hd₁⟩ := h₁ p₀
  obtain ⟨d₂, hd₂⟩ := h₂ p₀
  obtain ⟨d₃, hd₃⟩ := M.tie.cover p₀
  obtain ⟨c₀, e₁, e₂, e₃⟩ := ho d₁ d₂ d₃
  have hc₀ : s c₀ ≠ 0 := by
    rw [hs, e₁, e₂, e₃]
    exact mul_ne_zero (mul_ne_zero hd₁.1 hd₂.1) hd₃.1
  have hle : ∀ a ∈ chRing ℤ u₃ d₃, a ∈ chRing ℤ s c₀ := by
    refine map_adjoin_mem (RingHom.id Ω) (chRing ℤ s c₀).toSubring ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨c', e⟩ := ratio₃ hs ho hc₀ j
    rw [e₃] at e
    show u₃ j / u₃ d₃ ∈ chRing ℤ s c₀
    rw [← e]
    exact Algebra.subset_adjoin ⟨c', rfl⟩
  obtain ⟨N⟩ : Nonempty (PModel ℤ s) := by
    refine nonempty_pModel_of_chart ℤ Ω κ s ⟨c₀, hc₀, fun a => ?_⟩
    obtain ⟨t, ht, h0, hta⟩ := exists_mul_mem M.tie hd₃.1 a
    exact ⟨t * a, hle _ hta, t, hle _ ht, by rw [mul_div_cancel_left₀ _ h0]⟩
  refine ⟨N, ?_⟩

  obtain ⟨g, hg, -⟩ := GlobalTheory.T.existsUnique_dominating_map ℤ Ω κ₃ u₃ M ℤ Ω κ s N (RingHom.id Ω) fun p' => by
    obtain ⟨c, hc⟩ := N.tie.cover p'
    exact mem_ctrSet (RingHom.id Ω) (inChart_parts hs ho hc).2.2
  intro q a ha
  obtain ⟨h, hctr⟩ := exists_isCtrOf hg N.tie.gen q
  obtain ⟨c, hc⟩ := N.tie.cover q
  obtain ⟨b₁, b₂, b₃⟩ := inChart_parts hs ho hc
  let p : Cpt M.ξ := ⟨g q.1, h⟩
  obtain ⟨f₁, hf₁⟩ := h₁ p
  obtain ⟨f₂, hf₂⟩ := h₂ p
  obtain ⟨f₃, hf₃⟩ := M.tie.cover p
  have k₁ := inChart_down hctr hf₁ b₁
  have k₂ := inChart_down hctr hf₂ b₂
  have k₃ := inChart_down hctr hf₃ b₃
  have hR : ∀ a ∈ chRing ℤ s c, a ∈ regAt M.ξ p := chRing_le hs hc.1 _ k₁.2 k₂.2 k₃.2
  have hreg : regAt N.ξ q = regAt M.ξ p := by
    refine le_antisymm (fun a ha => ?_) (fun a ha => hctr.1 a ha)
    obtain ⟨t, ht, hu, hta⟩ := (SheetDecomposition.regular_function_chart_adjoin N.X Ω N.ξ ℤ κ s N.tie c q hc a).1 ha
    have hup : unitAt M.ξ p t := hctr.2 t (hR t ht) hu
    have e : a = t⁻¹ * (t * a) := by rw [inv_mul_cancel_left₀ hu.1]
    rw [e]
    exact mul_mem hup.2.2 (hR _ hta)
  rw [hreg] at ha ⊢
  exact hN p a ha
end GlobalTheory.CompanionTheory.Ar.HtJoin
