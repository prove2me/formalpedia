-- Prove2me | Theorems.hex_1d.hex_70.Thm_GlobalTheory_ChowIncl_isChowFormInt_linSubst_of_irreducible
-- name    : GlobalTheory.ChowIncl.isChowFormInt_linSubst_of_irreducible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:43:03.262895+00:00
-- url     : https://prove2.me/theorems/1d70d7f1-2d02-5bbe-ad4e-248c2a0c32f6
-- title:
--   Chow Incl: is Chow Form Int lin Subst of irreducible
-- statement:
--   The Chow Incl construction uses the is Chow Form Int lin Subst of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L14-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L14-L51

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_49.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormCoordinateSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChowIncl
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
variable {K : Type} [Field K] {N n : ℕ}

theorem GlobalTheory.ChowIncl.isChowFormInt_linSubst_of_irreducible {M : Matrix (Fin N) (Fin n) K} {P : Matrix (Fin n) (Fin N) K}
    (h : M * P = 1) {I : Ideal (MvPolynomial (Fin N) K)} {I' : Ideal (MvPolynomial (Fin n) K)}
    (hI : ∀ g, g ∈ I' ↔ coordSubst M g ∈ I) {D δ : ℕ} {f : MvPolynomial (Fin (D + 1) × Fin N) K}
    (hf : IsChowFormInt I D δ f) (hirr : Irreducible (linSubst M f)) : IsChowFormInt I' D δ (linSubst M f) := by sorry
