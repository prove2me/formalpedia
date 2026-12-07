-- Prove2me | solution 1 for GlobalTheory.FlatEisHol.analyticOnNhd_cosetSum_npow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:19.73398+00:00
-- url     : https://prove2.me/submissions/674db815-bb85-4dae-ab5a-70cf240f6cd5

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_a8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetConvolutionContinuation
import Theorems.hex_1e.hex_a0.Thm_GlobalTheory_Eis_analyticOnNhd_tsum_npow
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.FlatEisHol
open scoped NNReal
namespace GlobalTheory.FlatEisHol
theorem _root_.solution {G : Type} [Group G] (P Γ : Subgroup G) (Φ : G → ℂ) (h : G → ℝ≥0)
    (hpos : ∀ x, 0 < h x) (s₀ : ℂ) (σ₀ : ℝ)
    (hc : ∀ s : ℂ, σ₀ < s.re → ∀ g, GlobalTheory.Eis.CosetConv P Γ (fun x => Φ x * GlobalTheory.Doubling.npow (h x) (s - s₀)) g)
    (g : G) :
    AnalyticOnNhd ℂ (fun s => GlobalTheory.Eis.cosetSum P Γ (fun x => Φ x * GlobalTheory.Doubling.npow (h x) (s - s₀)) g)
      {s : ℂ | σ₀ < s.re} :=
  GlobalTheory.Eis.analyticOnNhd_tsum_npow (f := fun q => Φ (((Quot.out q : Γ) : G) * g))
    (a := fun q => h (((Quot.out q : Γ) : G) * g)) (fun _ => hpos _) (fun s hs => hc s hs g)
end GlobalTheory.FlatEisHol
