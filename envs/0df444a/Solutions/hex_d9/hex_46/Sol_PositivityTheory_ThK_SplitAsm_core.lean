-- Prove2me | solution 1 for PositivityTheory.ThK.SplitAsm.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:51:15.87253+00:00
-- url     : https://prove2.me/submissions/efc8106d-c3a5-4fb4-8275-ada442b098cb

import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitAsm
import Definitions.hex_0d.hex_de.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_00.hex_f3.Thm_PositivityTheory_ThK_SplitAsm_mk_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
open PositivityTheory.KCo PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitDict PositivityTheory.ThK ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
attribute [local instance] PositivityTheory.ThK.SplitAsm.measFv
attribute [local instance] PositivityTheory.ThK.SplitAsm.borelFv
namespace PositivityTheory.ThK.SplitAsm
theorem _root_.solution (hAU : ActsUniq) (v : Pl F) (G : Geo σ a a') (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (ν α β : (Fv F v)ˣ →* ℂˣ) (I : Submodule ℂ (GL (Fin (a + a')) (Fv F v) → ℂ))
    (f : (Matrix (Fin a) (Fin (a + a')) (Fv F v) → ℂ) → GL (Fin (a + a')) (Fv F v) → ℂ)
    (f' : (Matrix (Fin a') (Fin (a + a')) (Fv F v) → ℂ) → GL (Fin (a + a')) (Fv F v) → ℂ)
    (hlin : ∀ Φ ∈ SB _, ∀ Φ₁ ∈ SB _, ∀ c : ℂ, f (Φ + c • Φ₁) = f Φ + c • f Φ₁)
    (hlin' : ∀ Φ ∈ SB _, ∀ Φ₁ ∈ SB _, ∀ c : ℂ, f' (Φ + c • Φ₁) = f' Φ + c • f' Φ₁)
    (hmem : ∀ Φ ∈ SB _, f Φ ∈ I) (hmem' : ∀ Φ ∈ SB _, f' Φ ∈ I)
    (hinv : ∀ Φ ∈ SB _, ∀ g, f (omA ν β g 1 Φ) = f Φ) (hinv' : ∀ Φ ∈ SB _, ∀ g, f' (omB ν α g 1 Φ) = f' Φ)
    (heq : ∀ Φ ∈ SB _, ∀ h₁, f (omA ν β 1 h₁ Φ) = rtr h₁ (f Φ))
    (heq' : ∀ Φ ∈ SB _, ∀ h₁, f' (omB ν α 1 h₁ Φ) = rtr h₁ (f' Φ))
    (hon : ∀ y ∈ I, ∃ Φ ∈ SB _, f Φ = y) (hon' : ∀ y ∈ I, ∃ Φ ∈ SB _, f' Φ = y) (hnz : ∃ Φ ∈ SB _, f Φ ≠ 0)
    (hirr : ∀ N : Submodule ℂ (GL (Fin (a + a')) (Fv F v) → ℂ), N ≤ I → (∀ h₁, ∀ y ∈ N, rtr h₁ y ∈ N) → N = ⊥ ∨ N = I)
    (ι : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin a) (Fin (a + a')) (Fv F v) → ℂ))
    (ι' : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin a') (Fin (a + a')) (Fv F v) → ℂ))
    (hι : Set.BijOn ι (SB (Fin a × Fin (a + a') → Fv F v) : Set _) (SB (Matrix (Fin a) (Fin (a + a')) (Fv F v)) : Set _))
    (hι' : Set.BijOn ι' (SB (Fin a' × Fin (a + a') → Fv F v) : Set _) (SB (Matrix (Fin a') (Fin (a + a')) (Fv F v)) : Set _))
    (gl : UA σ G.V.J → GL (Fin a) (Fv F v)) (gl' : UA σ G.V'.J → GL (Fin a') (Fv F v))
    (hl : UA σ G.W.J → GL (Fin (a + a')) (Fv F v))
    (hRg : ∀ g ∈ UAt σ G.V (evFin F v), Reads v ι (om (g, 1)) (omA ν β (gl g) 1))
    (hRh : ∀ h ∈ UAt σ G.W (evFin F v), Reads v ι (om (1, h)) (omA ν β 1 (hl h)))
    (hRg' : ∀ g ∈ UAt σ G.V' (evFin F v), Reads v ι' (om' (g, 1)) (omB ν α (gl' g) 1))
    (hRh' : ∀ h ∈ UAt σ G.W (evFin F v), Reads v ι' (om' (1, h)) (omB ν α 1 (hl h)))
    (hhl : ∀ x, ∃ h ∈ UAt σ G.W (evFin F v), hl h = x) :
    ∃ (p : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] I) (p' : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] I),
      (∀ φ ∈ SB _, (p φ : GL (Fin (a + a')) (Fv F v) → ℂ) = f (ι φ)) ∧
      (∀ φ ∈ SB _, (p' φ : GL (Fin (a + a')) (Fv F v) → ℂ) = f' (ι' φ)) ∧
      (SB _).map p = ⊤ ∧ (SB _).map p' = ⊤ ∧ augAt om v ≤ LinearMap.ker p ∧ augAt om' v ≤ LinearMap.ker p' ∧
      (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ' ∈ SB _, ∀ φ₁ ∈ SB _, ∀ φ₁' ∈ SB _,
        Acts (evFin F v) (om (1, h)) φ φ₁ → Acts (evFin F v) (om' (1, h)) φ' φ₁' → p φ = p' φ' → p φ₁ = p' φ₁') ∧
      Nontrivial I ∧
      (∀ N : Submodule ℂ I, (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ₁ ∈ SB _,
        Acts (evFin F v) (om (1, h)) φ φ₁ → p φ ∈ N → p φ₁ ∈ N) → N = ⊥ ∨ N = ⊤) := by
  obtain ⟨p, hp, hpon⟩ := mk_p _ _ ι hι I f hlin hmem hon
  obtain ⟨p', hp', hpon'⟩ := mk_p _ _ ι' hι' I f' hlin' hmem' hon'

  have actA : ∀ (T : ((Fin a × Fin (a + a') → AF F) → ℂ) → _) (S : (Matrix (Fin a) (Fin (a + a')) (Fv F v) → ℂ) → _),
      Reads v ι T S → ∀ φ ∈ SB _, ∀ φ₁, Acts (evFin F v) T φ φ₁ → φ₁ ∈ SB _ → ι φ₁ = S (ι φ) := by
    intro T S hR φ hφ φ₁ h₁ _
    obtain ⟨φ₂, _, h₂, e⟩ := hR φ hφ
    rw [hAU F _ v T φ hφ φ₁ φ₂ h₁ h₂, e]
  have actB : ∀ (T : ((Fin a' × Fin (a + a') → AF F) → ℂ) → _) (S : (Matrix (Fin a') (Fin (a + a')) (Fv F v) → ℂ) → _),
      Reads v ι' T S → ∀ φ ∈ SB _, ∀ φ₁, Acts (evFin F v) T φ φ₁ → φ₁ ∈ SB _ → ι' φ₁ = S (ι' φ) := by
    intro T S hR φ hφ φ₁ h₁ _
    obtain ⟨φ₂, _, h₂, e⟩ := hR φ hφ
    rw [hAU F _ v T φ hφ φ₁ φ₂ h₁ h₂, e]
  refine ⟨p, p', hp, hp', hpon, hpon', ?_, ?_, ?_, ?_, ?_⟩
  · rw [augAt, Submodule.span_le]
    rintro z ⟨g, hg, φ, hφ, φ₁, hφ₁, hA, rfl⟩
    show p (φ₁ - φ) = 0
    rw [map_sub, sub_eq_zero]
    apply Subtype.ext
    rw [hp φ₁ hφ₁, hp φ hφ, actA _ _ (hRg g hg) φ hφ φ₁ hA hφ₁, hinv _ (hι.mapsTo hφ)]
  · rw [augAt, Submodule.span_le]
    rintro z ⟨g, hg, φ, hφ, φ₁, hφ₁, hA, rfl⟩
    show p' (φ₁ - φ) = 0
    rw [map_sub, sub_eq_zero]
    apply Subtype.ext
    rw [hp' φ₁ hφ₁, hp' φ hφ, actB _ _ (hRg' g hg) φ hφ φ₁ hA hφ₁, hinv' _ (hι'.mapsTo hφ)]
  · intro h hh φ hφ φ' hφ' φ₁ hφ₁ φ₁' hφ₁' hA hA' e
    apply Subtype.ext
    have e' := congrArg Subtype.val e
    rw [hp φ hφ, hp' φ' hφ'] at e'
    rw [hp φ₁ hφ₁, hp' φ₁' hφ₁', actA _ _ (hRh h hh) φ hφ φ₁ hA hφ₁, actB _ _ (hRh' h hh) φ' hφ' φ₁' hA' hφ₁',
      heq _ (hι.mapsTo hφ), heq' _ (hι'.mapsTo hφ'), e']
  · obtain ⟨Φ, hΦ, hne⟩ := hnz
    exact ⟨⟨⟨f Φ, hmem Φ hΦ⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  · intro N hN
    have hst : ∀ h₁, ∀ y ∈ N.map I.subtype, rtr h₁ y ∈ N.map I.subtype := by
      rintro h₁ _ ⟨y, hy, rfl⟩
      obtain ⟨φ, hφ, rfl⟩ : ∃ φ ∈ SB _, p φ = y := by
        have : y ∈ (SB _).map p := hpon ▸ Submodule.mem_top
        obtain ⟨φ, hφ, e⟩ := this
        exact ⟨φ, hφ, e⟩
      obtain ⟨h, hh, rfl⟩ := hhl h₁
      obtain ⟨φ₁, hφ₁, hA, e⟩ := hRh h hh φ hφ
      refine ⟨p φ₁, hN h hh φ hφ φ₁ hφ₁ hA hy, ?_⟩
      show (p φ₁ : GL (Fin (a + a')) (Fv F v) → ℂ) = rtr (hl h) (p φ : GL (Fin (a + a')) (Fv F v) → ℂ)
      rw [hp φ₁ hφ₁, hp φ hφ, e, heq _ (hι.mapsTo hφ)]
    rcases hirr (N.map I.subtype) (by rintro _ ⟨y, -, rfl⟩; exact y.2) hst with h0 | h1
    · left
      rw [eq_bot_iff]
      intro y hy
      have : (y : GL (Fin (a + a')) (Fv F v) → ℂ) ∈ N.map I.subtype := ⟨y, hy, rfl⟩
      rw [h0] at this
      exact (Submodule.mem_bot ℂ).2 (Subtype.ext ((Submodule.mem_bot ℂ).1 this))
    · right
      rw [eq_top_iff]
      intro y _
      have : (y : GL (Fin (a + a')) (Fv F v) → ℂ) ∈ N.map I.subtype := by rw [h1]; exact y.2
      obtain ⟨z, hz, e⟩ := this
      exact (Subtype.ext e : z = y) ▸ hz
end PositivityTheory.ThK.SplitAsm
