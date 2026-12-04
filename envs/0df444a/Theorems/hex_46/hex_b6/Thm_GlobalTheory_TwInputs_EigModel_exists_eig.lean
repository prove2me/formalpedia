-- Prove2me | Theorems.hex_46.hex_b6.Thm_GlobalTheory_TwInputs_EigModel_exists_eig
-- name    : GlobalTheory.TwInputs.EigModel.exists_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:37.401474+00:00
-- url     : https://prove2.me/theorems/46b627ed-3617-5a39-ad03-6dbbf77ad5d2
-- title:
--   Eig Model: exists eig
-- statement:
--   The Eig Model construction uses the exists eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MeetsReferenceOfMeetsAll.lean#L55-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MeetsReferenceOfMeetsAll.lean#L55-L77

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

theorem GlobalTheory.TwInputs.EigModel.exists_eig (hR : RowParam D Rw) (hS : ∀ k, placesOver D.host.E (D.host.g k) ⊆ (Sb : Set (PlE D.host)))
    (hv : ∀ (j : Fin D.R.m) σ π, D.what₂.isot (j.1 + 1) σ ≠ ⊥ → D.nd.goodRow σ → GlobalTheory.EigTie.IsRowPar Rw σ π →
      ∀ k P, IsSplitPl D.host P → P ∉ Sb → ∃ x : ↥D.LL0, D.what₂.embLL (x : D.what₂.LL) = heckeVal (cf.mu0 j) π k P) :
    ∃ eig, EigTrue D cf Rw Sb eig := by sorry
