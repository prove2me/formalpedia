-- Prove2me | solution 1 for PositivityTheory.RgHe.LowestKTypeUnitIntegral.exists_lowK_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:58.323101+00:00
-- url     : https://prove2.me/submissions/b721b0bd-0b53-49ca-8e25-c1bf16606bb3

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_d8.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_OfIntegralHolds
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.LowestKTypeUnitIntegral
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.MainNotions.BridgeCSchur
variable {n : ℕ}
namespace PositivityTheory.RgHe.LowestKTypeUnitIntegral
theorem _root_.solution {m : ℕ} {ε : Fin m → Bool} {lam : Fin m → ℝ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {σ : Matrix (Fin m) (Fin m) ℂ → (K →L[ℂ] K)} (hσ : IsDS ε lam σ) :
    ∃ v ∈ lowKSub ε lam σ, ‖v‖ = 1 := by
  obtain ⟨S, hS⟩ := hσ.2.2.2.2.2.1
  obtain ⟨v, hvS, hv0, -⟩ := hS.2.2.2.1
  have hle : S ≤ lowKSub ε lam σ := le_sSup hS
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, Submodule.smul_mem _ _ (hle hvS), ?_⟩
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
end PositivityTheory.RgHe.LowestKTypeUnitIntegral
