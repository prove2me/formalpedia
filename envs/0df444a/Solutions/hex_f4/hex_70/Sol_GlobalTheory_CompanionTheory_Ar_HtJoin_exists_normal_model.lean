-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.exists_normal_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:03:39.19405+00:00
-- url     : https://prove2.me/submissions/539bf773-a870-43ea-91ee-7ed14f99451b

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
import Theorems.hex_5d.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_inChart_up
import Theorems.hex_9b.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_exists_mul_mem
import Theorems.hex_9e.hex_3a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__18855f1b7e65
import Theorems.hex_65.hex_1c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__e6d71ae70af4
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_inChart_parts
import Theorems.hex_73.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_nonempty_pModel_of_chart
import Theorems.hex_0a.hex_57.Thm_GlobalTheory_T_exists_normal_dominating_model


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
variable {Ω₁ Ω₂ Ω : Type} [Field Ω₁] [Field Ω₂] [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution {κ₁ κ₂ : Type} [Finite κ₁] [Finite κ₂] (i₁ : Ω₁ →+* Ω) (i₂ : Ω₂ →+* Ω) (x₁ : κ₁ → Ω₁)
    (x₂ : κ₂ → Ω₂) {X₁ X₂ : Scheme.{0}} {ξ₁ : Spec (CommRingCat.of Ω₁) ⟶ X₁} {ξ₂ : Spec (CommRingCat.of Ω₂) ⟶ X₂}
    (hfin : letI := i₁.toAlgebra; Module.Finite Ω₁ Ω) (t₁ : CoordTie ℤ ξ₁ x₁) (t₂ : CoordTie ℤ ξ₂ x₂) :
    ∃ (κ' : Type) (_ : Finite κ') (y' : κ' → Ω) (M' : PModel ℤ y'), Flat.NormalCpt M'.ξ ∧
      (∀ p : Cpt M'.ξ, ∃ d, InChart M'.ξ (fun j => i₁ (x₁ j)) d p) ∧
      (∀ p : Cpt M'.ξ, ∃ d, InChart M'.ξ (fun j => i₂ (x₂ j)) d p) := by
  classical
  letI := i₁.toAlgebra
  obtain ⟨S, hS⟩ := hfin.fg_top
  obtain ⟨d₁, hd₁⟩ := t₁.cover ⟨genPt ξ₁, specializes_rfl⟩
  obtain ⟨d₂, hd₂⟩ := t₂.cover ⟨genPt ξ₂, specializes_rfl⟩
  let u₁ : κ₁ → Ω := fun j => i₁ (x₁ j)
  let u₂ : κ₂ → Ω := fun j => i₂ (x₂ j)
  let w : Option S → Ω := fun o => o.elim 1 Subtype.val
  let s : κ₁ × κ₂ × Option S → Ω := fun c => u₁ c.1 * u₂ c.2.1 * w c.2.2
  have hs : ∀ c, s c = u₁ c.1 * u₂ c.2.1 * w c.2.2 := fun _ => rfl
  have ho : ∀ (c₁ : κ₁) (c₂ : κ₂) (c₃ : Option S), ∃ c : κ₁ × κ₂ × Option S, c.1 = c₁ ∧ c.2.1 = c₂ ∧ c.2.2 = c₃ :=
    fun c₁ c₂ c₃ => ⟨(c₁, c₂, c₃), rfl, rfl, rfl⟩
  let c₀ : κ₁ × κ₂ × Option S := (d₁, d₂, none)
  have n₁ : u₁ d₁ ≠ 0 := (map_ne_zero i₁).2 hd₁.1
  have n₂ : u₂ d₂ ≠ 0 := (map_ne_zero i₂).2 hd₂.1
  have hc₀ : s c₀ ≠ 0 := by
    show u₁ d₁ * u₂ d₂ * 1 ≠ 0
    exact mul_ne_zero (mul_ne_zero n₁ n₂) one_ne_zero
  have hle : ∀ a ∈ chRing ℤ x₁ d₁, i₁ a ∈ chRing ℤ s c₀ := by
    refine map_adjoin_mem i₁ (chRing ℤ s c₀).toSubring ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨c', e⟩ := ratio₁ hs ho hc₀ j
    show i₁ (x₁ j / x₁ d₁) ∈ chRing ℤ s c₀
    rw [map_div₀]
    change s c' / s c₀ = u₁ j / u₁ d₁ at e
    show u₁ j / u₁ d₁ ∈ chRing ℤ s c₀
    rw [← e]
    exact Algebra.subset_adjoin ⟨c', rfl⟩
  have hb : ∀ b ∈ S, b ∈ chRing ℤ s c₀ := fun b hb => by
    obtain ⟨c', e⟩ := ratio₃ hs ho hc₀ (some ⟨b, hb⟩)
    change s c' / s c₀ = b / 1 at e
    rw [div_one] at e
    rw [← e]
    exact Algebra.subset_adjoin ⟨c', rfl⟩
  have hF : ∀ a : Ω, a ∈ Subfield.closure ((chRing ℤ s c₀ : Subalgebra ℤ Ω) : Set Ω) := by
    intro a
    have ha : a ∈ Submodule.span Ω₁ (S : Set Ω) := hS ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem b h => exact Subfield.subset_closure (hb b h)
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul r b _ h =>
      rw [Algebra.smul_def]
      refine mul_mem ?_ h
      obtain ⟨t, ht, h0, hta⟩ := exists_mul_mem t₁ hd₁.1 r
      have e : algebraMap Ω₁ Ω r = i₁ (t * r) / i₁ t := by
        rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero i₁).2 h0)]
        rfl
      rw [e]
      exact div_mem (Subfield.subset_closure (hle _ hta)) (Subfield.subset_closure (hle _ ht))
  obtain ⟨M₀⟩ : Nonempty (PModel ℤ s) := by
    refine nonempty_pModel_of_chart ℤ Ω _ s ⟨c₀, hc₀, fun a => ?_⟩
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 (hF a)
    have hcl : Subring.closure ((chRing ℤ s c₀ : Subalgebra ℤ Ω) : Set Ω) = (chRing ℤ s c₀).toSubring :=
      Subring.closure_eq (chRing ℤ s c₀).toSubring
    rw [hcl] at hy hz
    exact ⟨y, hy, z, hz, e.symm⟩
  obtain ⟨κ', hκ', y', M', f, hf, hnorm, -, -⟩ := GlobalTheory.T.exists_normal_dominating_model ℤ Ω _ s M₀ Ω
  have hf' : Dominates M'.ξ M₀.ξ f (RingHom.id Ω) := hf
  refine ⟨κ', hκ', y', M', hnorm, fun p => ?_, fun p => ?_⟩
  · obtain ⟨h, hctr⟩ := exists_isCtrOf hf' M'.tie.gen p
    obtain ⟨c, hc⟩ := M₀.tie.cover ⟨f p.1, h⟩
    exact ⟨_, inChart_up hctr (inChart_parts hs ho hc).1⟩
  · obtain ⟨h, hctr⟩ := exists_isCtrOf hf' M'.tie.gen p
    obtain ⟨c, hc⟩ := M₀.tie.cover ⟨f p.1, h⟩
    exact ⟨_, inChart_up hctr (inChart_parts hs ho hc).2.1⟩
end GlobalTheory.CompanionTheory.Ar.HtJoin
