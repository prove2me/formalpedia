-- Prove2me | Theorems.hex_0b.hex_7e.Thm_GlobalTheory_TensorValue_transfer
-- name    : GlobalTheory.TensorValue.transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:56:40.733138+00:00
-- url     : https://prove2.me/theorems/0b7e21fa-6281-5440-8e0c-b573262e09f8
-- title:
--   Tensor Value: transfer
-- statement:
--   The Tensor Value construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L235-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L235-L251

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TensorValue
open Formalism.L2.LamCM

theorem GlobalTheory.TensorValue.transfer {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} (la : ∀ t, Fin (N t) → ℕ) {K : Type} [Field K]
    [CharZero K] (G : MvPolynomial (FrVar N) K) (x : TIdx la → K)
    (h : ∀ y : ∀ t, Matrix (Fin (N t)) (Fin (N t)) K, (∀ t, (y t).det ≠ 0) → evalFr G y = tval la x y)
    (S : Type) [CommRing S] (φ : K →+* S) (y : ∀ t, Matrix (Fin (N t)) (Fin (N t)) S) :
    evalFr (map φ G) y = tval la (fun I => φ (x I)) y := by sorry
