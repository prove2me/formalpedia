-- Prove2me | Theorems.hex_3c.hex_69.Thm_GlobalTheory_CovHt_Link_SemiCont_drAt_lowerSemicont
-- name    : GlobalTheory.CovHt.Link.SemiCont.drAt_lowerSemicont
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T21:53:56.205035+00:00
-- url     : https://prove2.me/theorems/3c691f4d-3af0-5bf5-9ceb-7e77fb2a8fbe
-- title:
--   Semi Cont: dr At lower Semicont
-- statement:
--   The Semi Cont construction uses the dr At lower Semicont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointAffineApprox.lean#L349-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointAffineApprox.lean#L349-L391

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlag
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_da.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasis
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValues
import Definitions.hex_3f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointAffineApprox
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Guard GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.FlagEmb (StabBasis Tn)
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.SemiCont
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
set_option maxHeartbeats 1600000
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.AllWt

theorem GlobalTheory.CovHt.Link.SemiCont.drAt_lowerSemicont : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag)
    (k : s.Comp) (la : AllWt.Weight S.Dw) (f : (Φ.C k).Y.Fn), f ∈ (Φ.C k).Y.H0 ((Φ.C k).Lw la) →
    ∀ (p : ℕ) [Fact p.Prime] (x : Sp ℂ_[p] ⟶ (Φ.C k).Y.X) (δ : ℝ), 0 < δ →
    ∃ (U : (Φ.C k).Y.X.Opens) (hU : IsAffineOpen U) (ε : Γ((Φ.C k).Y.X, U) →+* ℂ_[p]), x = spMap ε ≫ hU.fromSpec ∧
      ∃ (t : Finset Γ((Φ.C k).Y.X, U)) (η : ℝ), 0 < η ∧ ∀ ε' : Γ((Φ.C k).Y.X, U) →+* ℂ_[p],
        (∀ h ∈ t, ‖ε' h - ε h‖ < η) → drAt Φ k la p x f - δ < drAt Φ k la p (spMap ε' ≫ hU.fromSpec) f := by sorry
