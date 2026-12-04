-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.eig_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:21:43.36272+00:00
-- url     : https://prove2.me/submissions/6fed0afb-b918-4abe-b4bc-027ac6879ac8

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
theorem _root_.solution {eig'} (h : EigTrue D cf Rw Sb eig) (h' : EigTrue D cf Rw Sb eig') (j : Fin D.R.m) {σ}
    (h1 : D.what₂.isot (j.1 + 1) σ ≠ ⊥) (h2 : D.nd.goodRow σ) {P} (hP : IsSplitPl D.host P) (hS : P ∉ Sb) {k}
    (hk : 1 ≤ k) (hk' : k ≤ D.R.r) : eig (j.1 + 1) σ k P = eig' (j.1 + 1) σ k P :=
  Subtype.ext (D.what₂.embLL.injective
    (((h j σ h1 h2 P hP hS).2 k hk hk').trans ((h' j σ h1 h2 P hP hS).2 k hk hk').symm))
end GlobalTheory.TwInputs.EigModel
