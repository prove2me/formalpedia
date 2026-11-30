-- Prove2me | Theorems.hex_1e.hex_0a.Thm_GlobalTheory_LeviConstTerm_continuous_conjN
-- name    : GlobalTheory.LeviConstTerm.continuous_conjN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:30:55.687403+00:00
-- url     : https://prove2.me/theorems/1e0a4adf-dd2a-5466-bca9-478f29f3c511
-- title:
--   Levi Const Term: continuous conj N
-- statement:
--   The Levi Const Term construction uses the continuous conj N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L84-L93

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.LeviConstTerm
variable {R : Type} [CommRing R] {a r : ℕ}

theorem GlobalTheory.LeviConstTerm.continuous_conjN [TopologicalSpace R] [IsTopologicalRing R] (m n : Matrix (Fin a) (Fin a) R) :
    Continuous (conjN (r := r) m n) := by sorry
