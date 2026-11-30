-- Prove2me | solution 1 for WlocSk.Port.schur_orthogonality_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:18.066186+00:00
-- url     : https://prove2.me/submissions/4c477dea-31e7-45a6-bb58-6d6106b2a89e

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_d9.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SchurOrthogonalityRelations
import Theorems.hex_de.hex_7d.Thm_WlocSk_Port_conjP_measurableEmbedding
import Theorems.hex_52.hex_8a.Thm_WlocSk_Port_haar_transport
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_33.hex_76.Thm_PIW_HCFdeg_formal_degree_abstract_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WlocSk WlocSk.Port
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open PI.UpqRep
namespace WlocSk.Port
theorem _root_.solution : WlocSk.SchurG := by
  intro k r z c u v b H _ _ _ σ Vp _ _ _ π w μG μS ν μW μN hyp
  obtain ⟨_, hσ, _, _, hG, _⟩ := hyp
  obtain ⟨P, ⟨⟨hPu, hPJ⟩, _⟩, hDS⟩ := hσ
  have : Nontrivial H := hDS.2.1
  obtain ⟨d₀, hd₀, hF⟩ := PIW.HCFdeg.formal_degree_abstract_form _ (Formalism.MainNotions.CayleySignature.eps48 k r) H (fun g => σ (P⁻¹ * g * P))
    hDS.2.2.1 hDS.2.2.2.1 hDS.2.2.2.2.1
  have : SigmaFinite μG := hG.1
  have hPJ' : Pᴴ * PI.UpqRep.Jm (Formalism.MainNotions.CayleySignature.eps48 k r) * P = PI.UpqRep.Hpk k r := hPJ
  have hconc : μG {x | Matrix.of x ∉ PI.UpqRep.UH (Pᴴ * PI.UpqRep.Jm (Formalism.MainNotions.CayleySignature.eps48 k r) * P)} = 0 := by
    rw [hPJ']; exact hG.2.2.1
  have hinv : ∀ s ∈ PI.UpqRep.UH (Pᴴ * PI.UpqRep.Jm (Formalism.MainNotions.CayleySignature.eps48 k r) * P),
      μG.map (fun x => Matrix.of.symm (s * Matrix.of x)) = μG := by
    rw [hPJ']; intro s hs; exact hG.2.2.2 s hs
  obtain ⟨cc, hc0, hctop, hμ⟩ := haar_transport (Formalism.MainNotions.CayleySignature.eps48 k r) P hPu μG hG.2.1 hconc hinv
  have hE := conjP_measurableEmbedding (Formalism.MainNotions.CayleySignature.eps48 k r) P hPu
  have hct : 0 < cc.toReal := ENNReal.toReal_pos hc0 hctop
  refine ⟨d₀ / cc.toReal, div_pos hd₀ hct, fun v₁ w₁ v₂ w₂ => ?_⟩
  obtain ⟨hI, hV⟩ := hF v₁ w₁ v₂ w₂
  have hfun : (fun g : UJ (Formalism.MainNotions.CayleySignature.eps48 k r) =>
      (fun x : Formalism.QuantumDeterminants.Mt k r => ⟪w₁, σ (Matrix.of x) v₁⟫_ℂ * star ⟪w₂, σ (Matrix.of x) v₂⟫_ℂ)
        (conjPrime₂ (Formalism.MainNotions.CayleySignature.eps48 k r) P g)) =
      fun g => coefOn (ε := Formalism.MainNotions.CayleySignature.eps48 k r) (fun g => σ (P⁻¹ * g * P)) v₁ w₁ g *
        star (coefOn (ε := Formalism.MainNotions.CayleySignature.eps48 k r) (fun g => σ (P⁻¹ * g * P)) v₂ w₂ g) := rfl
  rw [hμ]
  refine ⟨?_, ?_⟩
  · rw [hE.integrable_map_iff]
    show Integrable ((fun x : Formalism.QuantumDeterminants.Mt k r =>
      ⟪w₁, σ (Matrix.of x) v₁⟫_ℂ * star ⟪w₂, σ (Matrix.of x) v₂⟫_ℂ) ∘ conjPrime₂ (Formalism.MainNotions.CayleySignature.eps48 k r) P) _
    rw [Function.comp_def, hfun]
    exact hI.smul_measure hctop
  · rw [hE.integral_map, hfun, integral_smul_measure, hV]
    rw [Complex.real_smul]
    have hd₀' : (d₀ : ℂ) ≠ 0 := by exact_mod_cast hd₀.ne'
    have hc' : (cc.toReal : ℂ) ≠ 0 := by exact_mod_cast hct.ne'
    push_cast
    field_simp
end WlocSk.Port
