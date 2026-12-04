-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_Dbl_Cpt_bdd__b8efff2a10f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:55:29.994056+00:00
-- url     : https://prove2.me/submissions/20701bc4-52be-4734-a606-493443511b82

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThK.Dbl
namespace Cpt
theorem _root_.solution {m : ℕ} {J' : Matrix (Fin m) (Fin m) E} (h : Cpt σ J) (h' : Cpt σ J') {f : UA σ J × UA σ J' → ℂ}
    (hc : Continuous f) (hi : ∀ γ ∈ ratU σ J, ∀ δ ∈ ratU σ J', ∀ g g', f (γ * g, δ * g') = f (g, g')) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨Ω, hΩ, cov⟩ := h.cov
  obtain ⟨Ω', hΩ', cov'⟩ := h'.cov
  obtain ⟨C, hC⟩ := (hΩ.prod hΩ').exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨γ, hγ, hg⟩ := cov x.1
  obtain ⟨δ, hδ, hg'⟩ := cov' x.2
  exact (hi γ hγ δ hδ x.1 x.2 ▸ hC (γ * x.1, δ * x.2) ⟨hg, hg'⟩ :)
end Cpt
end GlobalTheory.ThK.Dbl
