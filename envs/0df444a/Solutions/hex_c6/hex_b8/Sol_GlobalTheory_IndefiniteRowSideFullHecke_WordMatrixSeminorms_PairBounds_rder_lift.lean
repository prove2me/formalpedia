-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms.PairBounds.rder_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:49.085838+00:00
-- url     : https://prove2.me/submissions/87a2996a-7e74-44ac-ae4c-4682db1de4dd

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.MixModel GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
variable {D : D7}
variable {A d : ℕ} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {θ : InfFam D} {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
namespace GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
namespace PairBounds
theorem _root_.solution (H : PairBounds A d ψ om θ μ 𝓕) {τ : D.what₂.Tau} {X : Matrix (Fin S.rank) (Fin S.rank) ℂ}
    (hX : X ∈ lieAt S τ) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) {ν : Measure (GA D T)} {𝓖 : Set (GA D T)}
    (hν : ν.IsHaarMeasure) (h𝓖 : IsFundamentalDomain (GQ T) 𝓖 ν) {G : GA D T → ℂ} (hG : RapidMeas T G) :
    Rder θ S τ X (lift om ν 𝓖 f G) = lift om ν 𝓖 (dOm om θ τ X f) G :=
  funext fun g => (H.lift_deriv τ X hX f hf ν 𝓖 hν h𝓖 G hG g).deriv
end PairBounds
end GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
