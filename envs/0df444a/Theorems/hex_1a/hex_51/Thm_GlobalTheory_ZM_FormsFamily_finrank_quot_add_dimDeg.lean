-- Prove2me | Theorems.hex_1a.hex_51.Thm_GlobalTheory_ZM_FormsFamily_finrank_quot_add_dimDeg
-- name    : GlobalTheory.ZM.FormsFamily.finrank_quot_add_dimDeg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:11:45.40144+00:00
-- url     : https://prove2.me/theorems/1a51c1bc-4550-4f40-923e-4b1b4b147591
-- title:
--   Forms Family: finrank quot add dim Deg
-- statement:
--   The Forms Family construction uses the finrank quot add dim Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L108-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L108-L115

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]

theorem GlobalTheory.ZM.FormsFamily.finrank_quot_add_dimDeg [Finite σ] (K : Type) [Field K] [Algebra R K] (I : Ideal (MvPolynomial σ R))
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I) (e : ℕ) :
    finrank K (K ⊗[R] (homogeneousSubmodule σ R e ⧸ formsIn I e)) + dimDeg (I.map (map (algebraMap R K))) e =
      Nat.card {m : σ →₀ ℕ | m.degree = e} := by sorry
