-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.eig_eq_heckeVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:59:14.113957+00:00
-- url     : https://prove2.me/submissions/71cc9c02-840e-490f-8430-3e9be67aa230

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.EigModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.Triple (heckeVal satake muBase)
variable {D : D7}
variable {cf : CharFrame D} {Rw : RowSide D} {Sb : Finset (PlE D.host)} {eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0}
namespace GlobalTheory.TwInputs.EigModel
theorem _root_.solution (h : EigTrue D cf Rw Sb eig) (j : Fin D.R.m) {σ} (h1 : D.what₂.isot (j.1 + 1) σ ≠ ⊥)
    (h2 : D.nd.goodRow σ) {π} (hπ : GlobalTheory.EigTie.IsRowPar Rw σ π) {P} (hP : IsSplitPl D.host P) (hS : P ∉ Sb) {k}
    (hk : 1 ≤ k) (hk' : k ≤ D.R.r) :
    D.what₂.embLL (eig (j.1 + 1) σ k P : D.what₂.LL) = heckeVal (cf.mu0 j) π k P := by
  rw [(h j σ h1 h2 P hP hS).2 k hk hk', heckeVal, satake, hπ.2 P hP]
end GlobalTheory.TwInputs.EigModel
