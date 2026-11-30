-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.centFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:15:26.834216+00:00
-- url     : https://prove2.me/submissions/43e722a8-d6c8-41ce-afa5-ada863e445f5

import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_b0.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FinD
import Definitions.hex_3c.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_CentFin
import Theorems.hex_99.hex_3c.Thm_UpperTheory_V_Z_Sym_Tf_finD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open UpperTheory.V.Z.Sym
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Tf.CentFin := by
  intro Γ G V _ _ _ _ B hB tw f hf δ
  classical
  obtain ⟨S₀, hS₀⟩ := hB.cls
  choose D hD using fun g : G => UpperTheory.V.Z.Sym.Tf.finD B hB tw f hf g g
  let rep : G → Γ → Γ := fun g d =>
    if h : ∃ γ : Γ, ∃ z ∈ B.Γ₀, γ⁻¹ * δ * tw.θΓ γ = d * z then h.choose else 1
  have rep_spec : ∀ g d, (∃ γ : Γ, ∃ z ∈ B.Γ₀, γ⁻¹ * δ * tw.θΓ γ = d * z) →
      ∃ z ∈ B.Γ₀, (rep g d)⁻¹ * δ * tw.θΓ (rep g d) = d * z := by
    intro g d h
    simp only [rep, dif_pos h]
    exact h.choose_spec
  refine ⟨S₀.biUnion (fun g => (D g).image (fun d => B.ι (rep g d) * g)), ?_⟩
  intro y hy
  obtain ⟨γ, g, hg, u, hu, rfl⟩ := hS₀ y
  have hcomm : ∀ c : Γ, tw.θ (B.ι c) = B.ι (tw.θΓ c) := tw.comm
  have expand : (B.ι γ * g * u)⁻¹ * B.ι δ * tw.θ (B.ι γ * g * u) =
      u⁻¹ * (g⁻¹ * B.ι (γ⁻¹ * δ * tw.θΓ γ) * tw.θ g) * tw.θ u := by
    simp only [map_mul, map_inv, hcomm]
    group
  have hne : f (g⁻¹ * B.ι (γ⁻¹ * δ * tw.θΓ γ) * tw.θ g) ≠ 0 := by
    intro h0
    apply hy
    show f ((B.ι γ * g * u)⁻¹ * B.ι δ * tw.θ (B.ι γ * g * u)) = 0
    rw [expand]
    have e1 := hf.right ⟨u, hu⟩ (u⁻¹ * (g⁻¹ * B.ι (γ⁻¹ * δ * tw.θΓ γ) * tw.θ g))
    have e2 := hf.left ⟨u⁻¹, B.U.inv_mem hu⟩ (g⁻¹ * B.ι (γ⁻¹ * δ * tw.θΓ γ) * tw.θ g)
    simp only at e1 e2
    rw [e1, e2, h0, mul_zero, mul_zero]
  obtain ⟨d, hd, z₂, hz₂, hγ⟩ := hD g (γ⁻¹ * δ * tw.θΓ γ) hne
  obtain ⟨z₁, hz₁, hr⟩ := rep_spec g d ⟨γ, z₂, hz₂, hγ⟩
  set r := rep g d with hr_def
  have hdr : d = r⁻¹ * δ * tw.θΓ r * z₁⁻¹ := eq_mul_inv_of_mul_eq hr.symm
  have hc : z₁⁻¹ * z₂ ∈ Subgroup.center Γ :=
    B.cenΓ (B.Γ₀.mul_mem (B.Γ₀.inv_mem hz₁) hz₂)
  have hx : γ * r⁻¹ ∈ tw.Cent δ := by
    refine ⟨z₁⁻¹ * z₂, B.Γ₀.mul_mem (B.Γ₀.inv_mem hz₁) hz₂, ?_⟩
    calc (γ * r⁻¹)⁻¹ * δ * tw.θΓ (γ * r⁻¹)
        = r * (γ⁻¹ * δ * tw.θΓ γ) * (tw.θΓ r)⁻¹ := by
          simp only [map_mul, map_inv]
          group
      _ = r * (d * z₂) * (tw.θΓ r)⁻¹ := by rw [hγ]
      _ = δ * (tw.θΓ r * (z₁⁻¹ * z₂)) * (tw.θΓ r)⁻¹ := by
          rw [hdr]
          group
      _ = δ * ((z₁⁻¹ * z₂) * tw.θΓ r) * (tw.θΓ r)⁻¹ := by
          rw [(Subgroup.mem_center_iff.mp hc (tw.θΓ r)).symm]
      _ = δ * (z₁⁻¹ * z₂) := by group
  refine ⟨⟨γ * r⁻¹, hx⟩, B.ι r * g, ?_, u, hu, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
  · show B.ι γ * g * u = B.ι (γ * r⁻¹) * (B.ι r * g) * u
    rw [map_mul, map_inv]
    group
end UpperTheory.V.Z.Sym.Tf
