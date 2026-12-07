-- Prove2me | Theorems.hex_26.hex_b3.Thm_GlobalTheory_UseLoc_InstPoly_dvd_of_not_isUnit
-- name    : GlobalTheory.UseLoc.InstPoly.dvd_of_not_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:22:31.909843+00:00
-- url     : https://prove2.me/theorems/26b3f2ba-dbd8-58bb-a139-7d7c78260726
-- title:
--   Inst Poly: dvd of not is Unit
-- statement:
--   The Inst Poly construction uses the dvd of not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L104-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L104-L135

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam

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

theorem GlobalTheory.UseLoc.InstPoly.dvd_of_not_isUnit (P : LocPrime l) (LL : FinExt l) {lam y : ↥(OL LL)} (hl : Irreducible lam)
    (hy : ¬ IsUnit y) : lam ∣ y := by sorry
