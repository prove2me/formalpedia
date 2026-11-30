-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.PT.edgeGeo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:58:46.760741+00:00
-- url     : https://prove2.me/submissions/f327f9b0-5534-41ed-805a-926d78b2add5

import Definitions.hex_b7.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_PtTopOf
import Definitions.hex_3d.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_EdgeGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT
private lemma conj_toAdd {Γ : Type} [Group Γ] {m : ℕ} (x : Γ →* Multiplicative (ZMod m)) (s h : Γ) :
    (x (s * h * s⁻¹)).toAdd = (x h).toAdd := by
  have e : x (s * h * s⁻¹) = x h := by
    rw [map_mul, map_mul, map_inv, mul_comm (x s) (x h), mul_inv_cancel_right]
  rw [e]
private lemma mul_toAdd {Γ : Type} [Group Γ] {m : ℕ} (x : Γ →* Multiplicative (ZMod m)) (g h : Γ) :
    (x (g * h)).toAdd = (x g).toAdd + (x h).toAdd := by
  rw [map_mul, toAdd_mul]
end

set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT
namespace UpperTheory.V.Z.Kato.Sym.PT
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Sym.PT.EdgeGeo := by
  intro Γ _ m Δ x y η hc
  refine ⟨fun g hg h hh => ?_, fun σ hσ g hg h hh => ?_⟩
  · have ha : g * h * g⁻¹ ∈ Δ := Δ.mul_mem (Δ.mul_mem hg hh) (Δ.inv_mem hg)
    have e : g * h * g⁻¹ * g = g * h := by group
    have h1 := hc _ ha g hg
    have h2 := hc g hg h hh
    rw [e, conj_toAdd x] at h1
    simp only [GlobalTheory.KEdge.edge]
    linear_combination h2 - h1
  · have hg' := hσ g hg
    have hh' := hσ h hh
    have e : σ * (g * h) * σ⁻¹ = (σ * g * σ⁻¹) * (σ * h * σ⁻¹) := by group
    have h1 := hc _ hg' _ hh'
    have h2 := hc g hg h hh
    rw [conj_toAdd x, conj_toAdd y] at h1
    simp only [GlobalTheory.KEdge.edge, e, mul_toAdd x, mul_toAdd y]
    linear_combination h1 - h2
end UpperTheory.V.Z.Kato.Sym.PT
