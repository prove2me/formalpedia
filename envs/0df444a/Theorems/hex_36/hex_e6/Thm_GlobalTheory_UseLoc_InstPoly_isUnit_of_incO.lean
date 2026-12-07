-- Prove2me | Theorems.hex_36.hex_e6.Thm_GlobalTheory_UseLoc_InstPoly_isUnit_of_incO
-- name    : GlobalTheory.UseLoc.InstPoly.isUnit_of_incO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:22:17.661401+00:00
-- url     : https://prove2.me/theorems/36e60ccc-13f6-52d6-a724-5f90047b31cf
-- title:
--   Inst Poly: is Unit of inc O
-- statement:
--   The Inst Poly construction uses the is Unit of inc O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L80-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L80-L102

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.InstPoly
open Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.UseLoc.InstPoly.isUnit_of_incO {LL LL' : FinExt l} (h : LL.1 ≤ LL'.1) (x : ↥(OL LL)) (hx : IsUnit (incO h x)) :
    IsUnit x := by sorry
