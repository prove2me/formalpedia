-- Prove2me | solution 1 for GlobalTheory.TowerRestrict.isoPart_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:40.943689+00:00
-- url     : https://prove2.me/submissions/04599a8f-ba20-4a1c-9281-e9115dadbca5

import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_bd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionsSquareIntegrableHeisenbergUnitary
import Definitions.hex_58.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormIsotropicPartAddMiddlePartStatement
import Definitions.hex_29.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionIsotropicSplitSmoothRealPointsStatement
import Definitions.hex_40.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionIsotropicRestrictionNeZeroStatement
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TowerRestrict
variable {D : D7}
variable {V V' W : HSp D} {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E)
namespace GlobalTheory.TowerRestrict
theorem _root_.solution {γ : Mx D W.rank r} (h : γ ∈ ratMx D W.rank r) : isoPart V W C γ ∈ ratL W V := by
  obtain ⟨γ₀, rfl⟩ := h
  exact ⟨γ₀ * (adj D C * V.gram), by
    show (γ₀ * (adj D C * V.gram)).map (incA D) = _
    rw [Matrix.map_mul]; rfl⟩
end GlobalTheory.TowerRestrict
