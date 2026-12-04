-- Prove2me | solution 1 for PositivityTheory.ThK.finAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:50.164651+00:00
-- url     : https://prove2.me/submissions/1bed972c-59f5-4ff8-b248-21106e0d988b

import Definitions.hex_4f.hex_77.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_CompDef
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Theorems.hex_cd.hex_9d.Thm_PositivityTheory_ThK_augAt_le
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {v : Pl F}
namespace PositivityTheory.ThK
theorem _root_.solution {ω ρ ω' ρ'} (L : IsLocRep G.M B.ψ om v ω ρ) (L' : IsLocRep G.M' B.ψ om' v ω' ρ') (hv : v ∉ X.T)
    (hs : G.M.vac v ∈ SB _) (hs' : G.M'.vac v ∈ SB _)
    (hirr : ∀ N : Submodule ℂ (_ → ℂ), augAt om' v ≤ N → N ≤ SB _ → (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ N, ∀ φ₁ ∈ SB _,
      Acts (evFin F v) (om' (1, h)) φ φ₁ → φ₁ ∈ N) → N = augAt om' v ∨ N = SB _)
    (p : Fn F a (a + a') v →ₗ[ℂ] (Fn F a' (a + a') v ⧸ augAt om' v))
    (h1 : (SB _).map p = (SB _).map (augAt om' v).mkQ) (h2 : augAt om v ≤ LinearMap.ker p)
    (h3 : ∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ' ∈ SB _, p φ = (augAt om' v).mkQ φ' →
      p (ω (1, h) φ) = (augAt om' v).mkQ (ω' (1, h) φ'))
    (h4 : p (G.M.vac v) = (augAt om' v).mkQ (G.M'.vac v)) (h5 : G.M'.vac v ∉ augAt om' v) :
    ∃ R, IsFinAt B G X om om' R v := by
  classical
  set q := (augAt om' v).mkQ with hq
  set Q := (SB (Fin a' × Fin (a + a') → Fv F v)).map q with hQ
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective Q.subtype Q.ker_subtype
  have hπ' : ∀ x (hx : x ∈ Q), π x = ⟨x, hx⟩ := fun x hx => LinearMap.congr_fun hπ ⟨x, hx⟩
  have mq : ∀ φ ∈ SB _, q φ ∈ Q := fun φ hφ => Submodule.mem_map_of_mem hφ
  have mp : ∀ φ ∈ SB _, p φ ∈ Q := fun φ hφ => h1 ▸ Submodule.mem_map_of_mem hφ
  have inj : ∀ x ∈ Q, ∀ y ∈ Q, π x = π y → x = y := fun x hx y hy h => by
    rw [hπ' x hx, hπ' y hy] at h; exact congrArg Subtype.val h
  let R : FinMaps F a a' :=
    { Pi := fun _ => Q
      p := fun u => if h : v = u then h ▸ (π ∘ₗ p) else 0
      p' := fun u => if h : v = u then h ▸ (π ∘ₗ q) else 0 }
  have e : R.p v = π ∘ₗ p := dif_pos rfl
  have e' : R.p' v = π ∘ₗ q := dif_pos rfl
  have on' : ∀ x : Q, ∃ φ ∈ SB _, q φ = x := fun x => x.2
  have on : ∀ x : Q, ∃ φ ∈ SB _, p φ = x := fun x => (h1.symm ▸ x.2 : x.1 ∈ (SB _).map p)
  have hx : ∀ x : Q, π x.1 = x := fun x => hπ' x.1 x.2
  have hne : π (q (G.M'.vac v)) ≠ 0 := fun h => h5 ((Submodule.Quotient.mk_eq_zero _).1
    (inj _ (mq _ hs') 0 Q.zero_mem (h.trans (map_zero π).symm)))
  have o1 := one_mem_UAt (σ := σ) G.V v
  have o1' := one_mem_UAt (σ := σ) G.V' v
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ⟨_, _, hne⟩, ?_, fun _ => ?_, fun _ h => absurd h hv⟩
  · rw [e, eq_top_iff]
    intro x _
    obtain ⟨φ, hφ, h⟩ := on x
    exact ⟨φ, hφ, by rw [LinearMap.comp_apply, h, hx]⟩
  · rw [e', eq_top_iff]
    intro x _
    obtain ⟨φ, hφ, h⟩ := on' x
    exact ⟨φ, hφ, by rw [LinearMap.comp_apply, h, hx]⟩
  · rw [e]
    exact h2.trans (LinearMap.ker_le_ker_comp _ _)
  · rw [e']
    exact (Submodule.ker_mkQ _).ge.trans (LinearMap.ker_le_ker_comp _ _)
  · intro h hh φ hφ φ' hφ' φ₁ _ φ₁' _ a1 a2 heq
    rw [e, e'] at heq ⊢
    rw [(L.acts 1 o1 h hh φ hφ _).1 a1, (L'.acts 1 o1' h hh φ' hφ' _).1 a2]
    exact congrArg π (h3 h hh φ hφ φ' hφ' (inj _ (mp _ hφ) _ (mq _ hφ') heq))
  · intro N hN
    rw [e] at hN
    have := hirr (SB _ ⊓ N.comap (π ∘ₗ q)) (le_inf (augAt_le om' v) fun φ hφ => by
        change π (q φ) ∈ N
        rw [show q φ = 0 from (Submodule.Quotient.mk_eq_zero _).2 hφ, map_zero]; exact N.zero_mem) inf_le_left
      fun h hh φ' hφ' φ₁' h₁ a2 => ⟨h₁, by
        obtain ⟨φ, hφ, hpq⟩ := on ⟨q φ', mq _ hφ'.1⟩
        have := hN h hh φ hφ _ (L.pres 1 o1 h hh φ hφ) ((L.acts 1 o1 h hh φ hφ _).2 rfl) (by
          change π (p φ) ∈ N
          rw [hpq]; exact hφ'.2)
        change π (q φ₁') ∈ N
        rw [(L'.acts 1 o1' h hh φ' hφ'.1 _).1 a2, ← h3 h hh φ hφ φ' hφ'.1 hpq]
        exact this⟩
    refine this.imp (fun h => ?_) fun h => ?_
    · rw [eq_bot_iff]
      intro x hxN
      obtain ⟨φ, hφ, hh⟩ := on' x
      have : φ ∈ augAt om' v := h ▸ (⟨hφ, by change π (q φ) ∈ N; rw [hh, hx]; exact hxN⟩ : φ ∈ SB _ ⊓ N.comap (π ∘ₗ q))
      exact Subtype.ext (hh.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 this))
    · rw [eq_top_iff]
      intro x _
      obtain ⟨φ, hφ, hh⟩ := on' x
      have : φ ∈ SB _ ⊓ N.comap (π ∘ₗ q) := h.symm ▸ hφ
      have h6 : π (q φ) ∈ N := this.2
      rwa [hh, hx] at h6
  · rw [e, e']
    exact ⟨congrArg π h4, fun h => hne ((congrArg π h4).symm.trans h)⟩
end PositivityTheory.ThK
