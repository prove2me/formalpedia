-- Prove2me | Theorems.hex_48.hex_a8.Thm_GlobalTheory_DefLift_ColComb_rename_subst
-- name    : GlobalTheory.DefLift.ColComb.rename_subst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:34:00.842342+00:00
-- url     : https://prove2.me/theorems/48a89bb2-7eb7-5998-aea2-7ca16770dd6c
-- title:
--   Col Comb: rename subst
-- statement:
--   The Col Comb construction uses the rename subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColLieOperatorEqSumColUnitaryActionBddDegree.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColLieOperatorEqSumColUnitaryActionBddDegree.lean#L19-L30

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLieStatement
import Definitions.hex_b9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.ColComb
variable {ι : Type} {m n : ℕ}

theorem GlobalTheory.DefLift.ColComb.rename_subst (a : ι → Matrix (Fin m) (Fin m) ℂ) (b : ι → Matrix (Fin n) (Fin n) ℂ) (Q : Pol ι n m) :
    MvPolynomial.rename (sw ι n m) (subst a b Q) =
      subst (fun ρ => (b ρ)ᵀ) (fun ρ => (a ρ)ᵀ) (MvPolynomial.rename (sw ι n m) Q) := by sorry
