-- Prove2me | Theorems.hex_1b.hex_db.Thm_GlobalTheory_GLq_GalSer_roots_minpoly_phi
-- name    : GlobalTheory.GLq.GalSer.roots_minpoly_phi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:18:43.297024+00:00
-- url     : https://prove2.me/theorems/1bdb3caa-5fc6-5391-93c4-c4f30c2139e6
-- title:
--   Gal Ser: roots minpoly phi
-- statement:
--   The Gal Ser construction uses the roots minpoly phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootsMinpolyPhi.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootsMinpolyPhi.lean#L120-L130

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.GalSer.roots_minpoly_phi (L : LabelDatum g) (τ : ℂ ≃+* ℂ) (x : Fbar g) :
    rootsBar (minpoly (ZMod g) (phi L τ x)) = (rootsBar (minpoly (ZMod g) x)).map (phi L τ) := by sorry
