-- Prove2me | Theorems.hex_12.hex_2f.Thm_GlobalTheory_CongOpen_rsmul_tmul
-- name    : GlobalTheory.CongOpen.rsmul_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T17:48:27.543159+00:00
-- url     : https://prove2.me/theorems/122f4204-1bb3-5ed2-a69b-d6de82105655
-- title:
--   Cong Open: rsmul tmul
-- statement:
--   The Cong Open construction uses the rsmul tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruenceUnitsBasisOfNbhds.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruenceUnitsBasisOfNbhds.lean#L15-L21

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_b2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceUnitsBasisOfNbhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongOpen
variable (L : Type) [Field L] [NumberField L]
local notation "A" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GlobalTheory.CongOpen.rsmul_tmul (a y : A) (x : L) :
    letI : Algebra A (AfE ℚ L) := Algebra.TensorProduct.rightAlgebra
    a • (x ⊗ₜ[ℚ] y : AfE ℚ L) = x ⊗ₜ (a * y) := by sorry
