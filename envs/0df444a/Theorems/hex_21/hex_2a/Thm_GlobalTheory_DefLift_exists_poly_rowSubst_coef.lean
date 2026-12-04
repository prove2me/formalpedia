-- Prove2me | Theorems.hex_21.hex_2a.Thm_GlobalTheory_DefLift_exists_poly_rowSubst_coef
-- name    : GlobalTheory.DefLift.exists_poly_rowSubst_coef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:37:56.126988+00:00
-- url     : https://prove2.me/theorems/212a2b9d-ac4d-5632-b7f5-4cfa502505a8
-- title:
--   Def Lift: exists poly row Subst coef
-- statement:
--   The Def Lift construction uses the exists poly row Subst coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L56-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L56-L91

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RowActCoefPolyAndUnitaryDense
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.DefLift
open GlobalTheory GlobalTheory.DefLift
variable {ι : Type} {m n : ℕ}

theorem GlobalTheory.DefLift.exists_poly_rowSubst_coef (τ : ι) (k l : Fin m) (f : Pol ι m n) (φ : Module.Dual ℂ (Pol ι m n)) :
    ∃ Q : MvPolynomial (Fin m × Fin m) ℂ,
      (∀ g : Matrix (Fin m) (Fin m) ℂ, φ (rowSubst n τ g f) = eval (fun x => g x.1 x.2) Q) ∧
      φ (rowLie n τ k l f) = eval (fun x => (1 : Matrix (Fin m) (Fin m) ℂ) x.1 x.2) (pderiv (k, l) Q) := by sorry
