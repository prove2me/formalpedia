-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift.SimplePole.rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:01.256886+00:00
-- url     : https://prove2.me/submissions/c726a509-dcfc-421f-a56f-f26a6155ed26

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_98.hex_4f.Thm_GlobalTheory_LFun_HasParamOff_paramFam
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_0e.hex_4c.Thm_GlobalTheory_LFun_norm_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
namespace GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
namespace SimplePole
theorem _root_.solution (h : SimplePole) (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (L : Submodule (𝓞 E) (Fin n → E)) {Vl : HeightOneSpectrum (𝓞 F) → Type} [∀ v, AddCommGroup (Vl v)]
    [∀ v, Module ℂ (Vl v)] (π : ∀ v, Representation ℂ (GLoc σ J v) (Vl v))
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) {r t : ℕ} (ht : r + 5 ≤ t) {c : Fam E}
    (μ χ : (AF F ⊗[F] E)ˣ →* Circle)
    (hc : ∀ w ∉ above E S, (c w).card = r ∧
      ∀ b ∈ c w, ‖(b : ℂ)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (((r : ℝ) - 1) / 2))
    (hπ : ∀ w ∉ above E S, paramFam σ J L π w = liftFam c (val μ) (val χ) t w) :
    ∃ Λ : ℂ → ℂ, MeromorphicOn Λ {s | ((r : ℝ) + 1) / 2 < s.re} ∧
      (∀ s : ℂ, ((t : ℝ) + 1) / 2 < s.re → Λ s = LSRep σ J L S π (val χ) s) ∧
      HasSimplePole Λ ((1 + (t : ℂ)) / 2) := by
  obtain ⟨-, -, ⟨Z, hZ⟩, h4⟩ := h F E S r t c _ (val μ) (val χ)
    ⟨hS, ht, fun w hw => ⟨(hc w hw).1, (hc w hw).2, norm_val μ w, norm_val χ w, hπ w hw⟩⟩
  exact ⟨_, (h4 Z hZ).1, (h4 Z hZ).2.2.1, (h4 Z hZ).2.2.2⟩
end SimplePole
end GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
