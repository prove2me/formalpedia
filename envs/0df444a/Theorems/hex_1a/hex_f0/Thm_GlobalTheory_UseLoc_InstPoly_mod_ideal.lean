-- Prove2me | Theorems.hex_1a.hex_f0.Thm_GlobalTheory_UseLoc_InstPoly_mod_ideal
-- name    : GlobalTheory.UseLoc.InstPoly.mod_ideal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:20:13.359831+00:00
-- url     : https://prove2.me/theorems/1af062cc-e44c-5993-b388-e195d43bfb42
-- title:
--   Inst Poly: mod ideal
-- statement:
--   The Inst Poly construction uses the mod ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L58-L73

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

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

theorem GlobalTheory.UseLoc.InstPoly.mod_ideal {O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] (φ : O →+* R) (J : Ideal R)
    (hφ : ∀ a ∈ IsLocalRing.maximalIdeal O, φ a ∈ J) {n r : ℕ} (A : Matrix (Fin n) (Fin n) O)
    (B : Matrix (Fin r) (Fin r) O) (χ : ℕ → O) (t : ℕ)
    (h : (A.map (IsLocalRing.residue O)).charpoly = (B.map (IsLocalRing.residue O)).charpoly *
      ∏ c ∈ Finset.Icc 1 t, (X - C (IsLocalRing.residue O (χ c)))) (k : ℕ) :
    ((A.map φ).charpoly - (B.map φ).charpoly * ∏ c ∈ Finset.Icc 1 t, (X - C (φ (χ c)))).coeff k ∈ J := by sorry
