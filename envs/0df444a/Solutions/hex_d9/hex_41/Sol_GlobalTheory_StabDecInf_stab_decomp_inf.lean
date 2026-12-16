-- Prove2me | solution 1 for GlobalTheory.StabDecInf.stab_decomp_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:15:57.647478+00:00
-- url     : https://prove2.me/submissions/9eb499c6-00c2-4c20-a621-7e64c6d9d664

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_ec.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementNondegenerate
import Definitions.hex_ce.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementHermitian
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_ad.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicFixedVectorDecomposition
import Theorems.hex_00.hex_ea.Thm_GlobalTheory_StabDecInf_stab_decomp_at
import Theorems.hex_7f.hex_77.Thm_GlobalTheory_FinUniq_det_ne_zero_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabDecInf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.StabDecInf
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ p ∈ UAt σ G.V (evI F), mat p *ᵥ incV F H.x = incV F H.x →
      ∃ (n m : UA σ G.V.J) (g₀ : UA σ G₁.V.J), n ∈ unip σ G.V H ∧ n ∈ UAt σ G.V (evI F) ∧
        IsLevi (W₁ := G₁.V) H 1 g₀ m ∧ m ∈ UAt σ G.V (evI F) ∧ g₀ ∈ UAt σ G₁.V (evI F) ∧ p = n * m := by
  intro F E _ _ _ _ _ σ B b a' G G₁ H H' hC hB hG hG₁ p hp hpx
  exact stab_decomp_at (evI F) hB hG.hV (GlobalTheory.FinUniq.det_ne_zero_herm hG₁.hV) hC.hH p hp hpx
end GlobalTheory.StabDecInf
