-- Prove2me | Theorems.hex_43.hex_f1.Thm_GlobalTheory_RelabDR_sum_sign_rename_neg_pow
-- name    : GlobalTheory.RelabDR.sum_sign_rename_neg_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:44.807315+00:00
-- url     : https://prove2.me/theorems/43f18227-7089-58ca-b595-63f4666b1dae
-- title:
--   Relab DR: sum sign rename neg pow
-- statement:
--   The Relab DR construction uses the sum sign rename neg pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionFibreDiscriminant.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionFibreDiscriminant.lean#L35-L41

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
import Definitions.hex_2b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionFibreDiscriminant
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDR

theorem GlobalTheory.RelabDR.sum_sign_rename_neg_pow (n : ℕ) :
    (∑ v : Equiv.Perm (Fin n), ((Equiv.Perm.sign v : ℤˣ) : ℤ) •
        rename v (∏ i : Fin n, (-X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - (i : ℕ)))) =
      ∏ i : Fin n, ∏ i' ∈ Finset.Ioi i, (X i' - X i) := by sorry
