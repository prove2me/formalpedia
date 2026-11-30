-- Prove2me | solution 1 for GlobalTheory.NabUniqCompare.exists_isNab_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:53.990176+00:00
-- url     : https://prove2.me/submissions/f3b337ff-41d1-4f96-a029-e60ae6990bea

import Mathlib
import Definitions.hex_52.hex_9d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndSt
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicChartValues
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_49.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChange
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NabUniqCompare
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.NabUniqCompare
theorem _root_.solution [StarRing (𝓞 E)] {nab : NabV Xo c} (h : IsNab Xo c nab) {S : Type} [CommRing S]
    [Algebra c.F S] (y : FrPt Xo c S) (v : ValAt Xo c y) (hv : PinAt Xo c y v) :
    ∃ nab₁ : NabV Xo c, IsNab Xo c nab₁ ∧ nab₁ y = v := by
  classical
  let Pt : Type 1 := Σ (R : Type) (_ : CommRing R) (_ : Algebra c.F R), FrPt Xo c R
  let Val : Pt → Type := fun p => @ValAt E _ _ _ H Dw l Xo c p.1 p.2.1 p.2.2.1 p.2.2.2
  let Pin : ∀ p : Pt, Val p → Prop := fun p => @PinAt E _ _ _ H Dw l Xo c _ p.1 p.2.1 p.2.2.1 p.2.2.2
  let N₀ : ∀ p : Pt, Val p := fun p => @nab p.1 p.2.1 p.2.2.1 p.2.2.2
  let N₁ : ∀ p : Pt, Val p := Function.update N₀ ⟨S, _, _, y⟩ v
  have hN : ∀ p, Pin p (N₁ p) := (Function.forall_update_iff N₀ Pin).2
    ⟨hv, fun p _ _ => @h.2 p.1 p.2.1 p.2.2.1 _ p.2.2.2⟩
  exact ⟨fun {R} _ _ z => N₁ ⟨R, _, _, z⟩, ⟨h.1, fun R _ _ _ z => hN ⟨R, _, _, z⟩⟩,
    Function.update_self _ _ _⟩
end GlobalTheory.NabUniqCompare
