-- Prove2me | solution 1 for GlobalTheory.Chain.exists_isStepWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:53.305695+00:00
-- url     : https://prove2.me/submissions/145e0647-2199-4cf5-aeb6-aaef0116633b

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsStdIsVacVec
import Theorems.hex_7c.hex_b5.Thm_GlobalTheory_Chain_exp_of_even
import Theorems.hex_09.hex_13.Thm_GlobalTheory_Chain_exp_of_odd
import Theorems.hex_a2.hex_25.Thm_GlobalTheory_Chain_hasInfExp_div
import Theorems.hex_7d.hex_8a.Thm_GlobalTheory_Chain_isHeckeChar_div
import Theorems.hex_c5.hex_de.Thm_Formalism_L2_Theta_resEta_inv
import Theorems.hex_1b.hex_1c.Thm_Formalism_L2_Theta_resEta_mul
import Theorems.hex_68.hex_09.Thm_Formalism_L2_Theta_resEta_parity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Chain
theorem _root_.solution (hW : GlobalTheory.Published.WeilRepresentationUnitaryPair) (k : Fin D.R.m)
    (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (V W : HSp D)
    (hV : V.rank % 2 = ((k : ℕ) + 1) % 2) (hW' : W.rank % 2 = (k : ℕ) % 2)
    (μ η : (AE D)ˣ →* Circle) (hμ : IsHeckeChar D μ) (hμe : ∀ τ, HasInfExp D μ τ (-(D.hc τ).e k)) (hμr : ResEta D μ 0)
    (hη : IsHeckeChar D η) (hηe : ∀ τ, HasInfExp D η τ (1 / 2)) (hηr : ResEta D η 1) :
    ∃ ω, IsStepWeil k ψ V W ω := by
  have hq := isHeckeChar_div hμ hη
  have hqr : ResEta D (μ * η⁻¹) (0 + 1) := resEta_mul hμr (resEta_inv hηr)
  by_cases hk : Even (k : ℕ)
  · have hk' := Nat.even_iff.1 hk
    obtain ⟨ω, hω⟩ := hW D ψ V W (μ * η⁻¹) μ hψ hq hμ (resEta_parity hqr (by omega)) (resEta_parity hμr (by omega))
    refine ⟨ω, _, _, hω, fun τ => ?_⟩
    rw [(exp_of_even hk τ).1, (exp_of_even hk τ).2]
    exact ⟨hasInfExp_div (hμe τ) (hηe τ), hμe τ⟩
  · have hk' := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hk)
    obtain ⟨ω, hω⟩ := hW D ψ V W μ (μ * η⁻¹) hψ hμ hq (resEta_parity hμr (by omega)) (resEta_parity hqr (by omega))
    refine ⟨ω, _, _, hω, fun τ => ?_⟩
    rw [(exp_of_odd hk τ).1, (exp_of_odd hk τ).2]
    exact ⟨hμe τ, hasInfExp_div (hμe τ) (hηe τ)⟩
end GlobalTheory.Chain
