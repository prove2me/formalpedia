-- Prove2me | Theorems.hex_0a.hex_48.Thm_P2M_GlobalTheory_SplitLift___apply_989814e6849e
-- name    : P2M_GlobalTheory_SplitLift___apply_989814e6849e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:20.819156+00:00
-- url     : https://prove2.me/theorems/0a4860d0-3d79-581d-a1ce-def4c3e4b2c2
-- title:
--   P2 M Global Theory Split Lift   apply 989814e6849e: P2 M Global Theory Split Lift   apply 989814e6849e
-- statement:
--   The P2 M Global Theory Split Lift   apply 989814e6849e construction uses the P2 M Global Theory Split Lift   apply 989814e6849e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L216-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L216-L218

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem P2M_GlobalTheory_SplitLift___apply_989814e6849e (s : SplitPlace L) (δ : L) (d : L⁺) (hd : δ * δ = algebraMap L⁺ L d) (hr : s.i δ ≠ 0)
    (q : s.v.adicCompletion L⁺ × s.v.adicCompletion L⁺ × AL L) :
    θ s δ d hd hr q = Ep s δ * ιs s q.1 + Em s δ * ιs s q.2.1 + (1 - ιs s 1) * q.2.2 := by sorry

alias «GlobalTheory».«SplitLift».«θ_apply» := P2M_GlobalTheory_SplitLift___apply_989814e6849e
