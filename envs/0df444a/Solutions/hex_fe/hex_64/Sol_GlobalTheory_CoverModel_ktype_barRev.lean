-- Prove2me | solution 1 for GlobalTheory.CoverModel.ktype_barRev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:16:47.329045+00:00
-- url     : https://prove2.me/submissions/3fbc7db4-4667-4737-8eca-5c53851eebcc

import Mathlib
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Definitions.hex_3c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesHarishChandra
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Theorems.hex_21.hex_23.Thm_GlobalTheory_CoverModel_barRev_K
import Theorems.hex_1d.hex_9d.Thm_GlobalTheory_CoverModel_wt_barRev
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Matrix MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters GlobalTheory.RealPar GlobalTheory.ConjDS GlobalTheory.CoverDS GlobalTheory.Chain.RealIt.LocalFromCover
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoverModel
variable {n : ℕ} {ε ε' : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.CoverModel
theorem _root_.solution (he : ∀ a, ε' a = ε a.rev) (h : ∀ g, σ g = σ' (barRev g))
    {Λ : Fin n → ℝ} {S : Submodule ℂ H} (hS : IsKTypeOf ε' σ' Λ S) : IsKTypeOf ε σ (nr Λ) S := by
  obtain ⟨h1, h2, h3, ⟨v, hv, hv0, hvw⟩, h5⟩ := hS
  have h' : ∀ g, σ' g = σ (barRev g) := fun g => by rw [h, barRev_barRev]
  refine ⟨h1, fun g hg x hx => ?_, fun S' hle hst => h3 S' hle fun g hg x hx => ?_,
    ⟨v, hv, hv0, wt_barRev (σ := σ) (σ' := σ') he h hvw⟩, fun μ x hx h0 hw => ?_⟩
  · rw [h]; exact h2 _ (barRev_K (sg_symm he) hg) _ hx
  · rw [h']; exact hst _ (barRev_K he hg) _ hx
  · have h6 := cdom_rev he (h5 (nr μ) x hx h0 (wt_barRev (σ := σ') (σ' := σ) (sg_symm he) h' hw))
    rwa [nr_nr] at h6
end GlobalTheory.CoverModel
