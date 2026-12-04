-- Prove2me | Theorems.hex_1d.hex_9d.Thm_GlobalTheory_CoverModel_wt_barRev
-- name    : GlobalTheory.CoverModel.wt_barRev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:08:05.210603+00:00
-- url     : https://prove2.me/theorems/1d9d0d0e-e315-50ff-8a19-1de5fa381c9f
-- title:
--   Cover Model: wt bar Rev
-- statement:
--   The Cover Model construction uses the wt bar Rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModelsAreCoverSeries.lean#L90-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModelsAreCoverSeries.lean#L90-L107

import Mathlib
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Definitions.hex_3c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesHarishChandra
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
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

theorem GlobalTheory.CoverModel.wt_barRev (he : ∀ a, ε' a = ε a.rev) (h : ∀ g, σ g = σ' (barRev g))
    {μ : Fin n → ℝ} {v : H} (hv : IsWtOn (Formalism.REAL.Kset ε') σ' μ v) :
    IsWtOn (Formalism.REAL.Kset ε) σ (nr μ) v := by sorry
