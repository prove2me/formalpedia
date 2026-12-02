-- Prove2me | Theorems.hex_14.hex_5b.Thm_GroundTheory_Automorphic_isometric_prod_diagForm_cons
-- name    : GroundTheory.Automorphic.isometric_prod_diagForm_cons
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:57:10.250532+00:00
-- url     : https://prove2.me/theorems/145bce20-0950-5195-b38f-a2767ded7224
-- title:
--   Automorphic: isometric prod diag Form cons
-- statement:
--   The Automorphic construction uses the isometric prod diag Form cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L218-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L218-L224

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.isometric_prod_diagForm_cons {n : ℕ} (a₀ : Fˣ) (a : Fin n → Fˣ) :
    HermitianForm.Isometric ((HermitianForm.ofUnit (E := A) a₀).prod (diagForm a))
      (diagForm (Fin.cons a₀ a : Fin (n + 1) → Fˣ)) := by sorry
