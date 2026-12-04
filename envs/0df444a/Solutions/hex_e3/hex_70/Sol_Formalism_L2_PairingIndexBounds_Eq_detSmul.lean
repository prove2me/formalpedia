-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.detSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:01:56.386409+00:00
-- url     : https://prove2.me/submissions/20dcb867-b59c-43d2-b334-79b4b891aac9

import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Definitions.hex_3a.hex_06.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdeal
import Theorems.hex_61.hex_ff.Thm_Formalism_L2_PairingIndexBounds_Eq_detId_eq_vol
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Matrix
variable (D : D7)
private theorem mem_smulLat_lemma [StarRing D.host.E] {N : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (g g' : Matrix (Fin N) (Fin N) D.host.E) (h1 : g' * g = 1) (h2 : g * g' = 1) (w : Fin N → D.host.E) :
    w ∈ SDLat.smulLat g L ↔ g' *ᵥ w ∈ L := by
  unfold SDLat.smulLat
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w', hw', rfl⟩
    change g' *ᵥ (g *ᵥ w') ∈ L
    rwa [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  · intro h
    refine ⟨_, h, ?_⟩
    change g *ᵥ (g' *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
private theorem vol_smul_lemma_2 [StarRing D.host.E] {N : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (g g' : Matrix (Fin N) (Fin N) D.host.E) (h1 : g' * g = 1) (h2 : g * g' = 1) :
    DN.vol D (SDLat.smulLat g L) = Submodule.span (𝓞 D.host.E) {g.det} * DN.vol D L := by
  have hc : ∀ (A B : Matrix (Fin N) (Fin N) D.host.E) (j : Fin N),
      (fun i => (A * B) i j) = A *ᵥ (fun i => B i j) := fun A B j => by
    funext i
    rfl
  unfold DN.vol
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨U, hU, rfl⟩
    have e : U.det = g.det * (g' * U).det := by
      rw [← Matrix.det_mul, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [e]
    refine Set.mul_mem_mul (Set.mem_singleton _) ⟨g' * U, fun j => ?_, rfl⟩
    rw [hc]
    exact (mem_smulLat_lemma D L g g' h1 h2 _).1 (hU j)
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
    rw [Set.mem_singleton_iff] at ha
    subst ha
    obtain ⟨U, hU, rfl⟩ := hb
    refine ⟨g * U, fun j => ?_, (Matrix.det_mul _ _).symm⟩
    rw [mem_smulLat_lemma D L g g' h1 h2, hc, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    exact hU j
end Formalism.L2.PairingIndexBounds.Eq
end
end

set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Matrix
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution : DetSmul D := by
  intro N L₀ L γ _ hL₀ hL
  letI := D.host.cmStar
  have hu : star (γ : Matrix (Fin N) (Fin N) D.host.E) * (γ : Matrix (Fin N) (Fin N) D.host.E) = 1 := (show _ ∧ _ from γ.2).1
  have hu2 : (γ : Matrix (Fin N) (Fin N) D.host.E) * star (γ : Matrix (Fin N) (Fin N) D.host.E) = 1 := (show _ ∧ _ from γ.2).2
  rw [detId_eq_vol D hL₀, detId_eq_vol D hL₀, vol_smul_lemma_2 D L _ _ hu hu2, mul_assoc]
end Formalism.L2.PairingIndexBounds.Eq
