-- Prove2me | Theorems.hex_0f.hex_90.Thm_GlobalTheory_SpanRing_coeff_aeval_of_isHomogeneous
-- name    : GlobalTheory.SpanRing.coeff_aeval_of_isHomogeneous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:07:08.890791+00:00
-- url     : https://prove2.me/theorems/0f90471e-abba-56ad-9427-13d5456c2e3f
-- title:
--   Span Ring: coeff aeval of is Homogeneous
-- statement:
--   The Span Ring construction uses the coeff aeval of is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetPencilMemHeckeAlgebra.lean#L22-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetPencilMemHeckeAlgebra.lean#L22-L46

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemHeckeAlgebraStatement
import Definitions.hex_58.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetPencilMemHeckeAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
open GlobalTheory GlobalTheory.SpanRing

theorem GlobalTheory.SpanRing.coeff_aeval_of_isHomogeneous {R : Type} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin 2) R) (h : P.IsHomogeneous n) (j : ℕ) :
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial R), 1] P).coeff j =
      ∑ d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin 2)) n,
        if d 0 = j then MvPolynomial.coeff d P else 0 := by sorry
