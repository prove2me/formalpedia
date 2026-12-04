-- Prove2me | Theorems.hex_2e.hex_ba.Thm_GlobalTheory_PMon_SubquotientAlgEquiv_map_one_algEquiv
-- name    : GlobalTheory.PMon.SubquotientAlgEquiv.map_one_algEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:33.103682+00:00
-- url     : https://prove2.me/theorems/2ebaed31-a901-516e-ab04-954a7998f0cc
-- title:
--   Subquotient Alg Equiv: map one alg Equiv
-- statement:
--   The Subquotient Alg Equiv construction uses the map one alg Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamBlockTriangularDiagonalBlocks.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamBlockTriangularDiagonalBlocks.lean#L44-L46

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamBlockTriangularDiagonalBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.SubquotientAlgEquiv

theorem GlobalTheory.PMon.SubquotientAlgEquiv.map_one_algEquiv {R S : Type} [CommRing R] [CommRing S] [Algebra S R] (σ : R ≃ₐ[S] R) {p : Type}
    [DecidableEq p] : (1 : Matrix p p R).map σ = 1 := by sorry
