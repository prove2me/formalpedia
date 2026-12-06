-- Prove2me | Theorems.hex_05.hex_4c.Thm_P2M_GlobalTheory_UnitaryClasses_cT_units_left__8994e0466948
-- name    : P2M_GlobalTheory_UnitaryClasses_cT_units_left__8994e0466948
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:32.146106+00:00
-- url     : https://prove2.me/theorems/054c62de-4e45-5996-a4d0-e886513eee40
-- title:
--   P2 M Global Theory Unitary Classes c T units left  8994e0466948: P2 M Global Theory Unitary Classes c T units left  8994e0466948
-- statement:
--   The P2 M Global Theory Unitary Classes c T units left  8994e0466948 construction uses the P2 M Global Theory Unitary Classes c T units left  8994e0466948 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CTUnitsLeft.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CTUnitsLeft.lean#L36-L37

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {K : Type} [Field K] (σ : K →+* K) {n : ℕ}

theorem P2M_GlobalTheory_UnitaryClasses_cT_units_left__8994e0466948 (k : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) : cT σ k.val * (cT σ (k⁻¹).val * X) = X := by sorry

alias «GlobalTheory».«UnitaryClasses».«cT_units_left'» := P2M_GlobalTheory_UnitaryClasses_cT_units_left__8994e0466948
