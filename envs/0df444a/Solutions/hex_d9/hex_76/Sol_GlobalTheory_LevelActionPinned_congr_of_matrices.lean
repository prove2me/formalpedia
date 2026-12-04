-- Prove2me | solution 1 for GlobalTheory.LevelActionPinned.congr_of_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:20:28.069567+00:00
-- url     : https://prove2.me/submissions/f6fa6d28-9308-45c5-bb85-3dbc081ce9b4

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelActionPinned
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
  Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (e : A ≃+* B) (S : Subring B) (β : GL (Fin n) B)
  {P Q : AddSubgroup (Fin n → A)} {𝔞 : Set A}
namespace GlobalTheory.LevelActionPinned
theorem _root_.solution {O La G : Type} [CommRing O] [AddCommGroup La] [Module O La] [Group G] (fv : La →+ (Fin n → A))
    (M : ℕ) (Mb Mh : Ideal O) (hcop : Mb ⊔ Mh = ⊤) (hM₀ : Mb * Mh = Ideal.span {(M : O)}) (lev : G → La →ₗ[O] La)
    (κ : G → Matrix (Fin n) (Fin n) A) (hdiv : ∀ x, ∀ w ∈ Q, fv x = M • w → ∃ x', x = M • x')
    (hlev : ∀ g, ∀ a ∈ Mh • (⊤ : Submodule O La), ∃ w ∈ Q, fv (lev g a) - κ g *ᵥ fv a = M • w)
    (hpres : ∀ g, ∀ w ∈ Q, κ g *ᵥ w ∈ Q)
    (hone : ∀ a ∈ Mh • (⊤ : Submodule O La), ∃ w ∈ Q, κ 1 *ᵥ fv a - fv a = M • w)
    (hmul : ∀ g h, ∀ a ∈ Mh • (⊤ : Submodule O La), ∃ w ∈ Q, κ (g * h) *ᵥ fv a - κ g *ᵥ κ h *ᵥ fv a = M • w) :
    (∀ a, lev 1 a - a ∈ Mb • (⊤ : Submodule O La)) ∧
      ∀ g h a, lev (g * h) a - lev g (lev h a) ∈ Mb • (⊤ : Submodule O La) := by
  have hM : (M : O) ∈ Mb := Ideal.mul_le_left (I := Mb) (J := Mh) (by rw [hM₀]; exact Ideal.mem_span_singleton_self _)
  have key : ∀ f : La →ₗ[O] La, (∀ a ∈ Mh • (⊤ : Submodule O La), ∃ w ∈ Q, fv (f a) = M • w) →
      ∀ a, f a ∈ Mb • (⊤ : Submodule O La) := by
    intro f hf a
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hcop ▸ Submodule.mem_top : (1 : O) ∈ Mb ⊔ Mh)
    obtain ⟨w, hw, e₁⟩ := hf (v • a) (Submodule.smul_mem_smul hv Submodule.mem_top)
    obtain ⟨x, hx⟩ := hdiv _ w hw e₁
    have e₂ : f a = u • f a + (M : O) • x := by
      rw [Nat.cast_smul_eq_nsmul, ← hx, map_smul, ← add_smul, huv, one_smul]
    rw [e₂]
    exact add_mem (Submodule.smul_mem_smul hu Submodule.mem_top) (Submodule.smul_mem_smul hM Submodule.mem_top)
  refine ⟨key (lev 1 - LinearMap.id) fun a ha => ?_, fun g h => key (lev (g * h) - lev g ∘ₗ lev h) fun a ha => ?_⟩
  · obtain ⟨w₁, h₁, e₁⟩ := hlev 1 a ha
    obtain ⟨w₂, h₂, e₂⟩ := hone a ha
    refine ⟨w₁ + w₂, add_mem h₁ h₂, ?_⟩
    rw [smul_add, ← e₁, ← e₂, LinearMap.sub_apply, map_sub, LinearMap.id_apply]
    abel
  · have ha' : lev h a ∈ Mh • (⊤ : Submodule O La) := by
      have := Submodule.mem_map_of_mem (f := lev h) ha
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    obtain ⟨w₁, h₁, e₁⟩ := hlev (g * h) a ha
    obtain ⟨w₂, h₂, e₂⟩ := hmul g h a ha
    obtain ⟨w₃, h₃, e₃⟩ := hlev h a ha
    obtain ⟨w₄, h₄, e₄⟩ := hlev g _ ha'
    refine ⟨w₁ + w₂ - κ g *ᵥ w₃ - w₄, sub_mem (sub_mem (add_mem h₁ h₂) (hpres g _ h₃)) h₄, ?_⟩
    rw [smul_sub, smul_sub, smul_add, ← Matrix.mulVec_smul, ← e₁, ← e₂, ← e₃, ← e₄, LinearMap.sub_apply, map_sub,
      LinearMap.comp_apply, Matrix.mulVec_sub]
    abel
end GlobalTheory.LevelActionPinned
