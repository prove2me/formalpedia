-- Prove2me | Theorems.hex_26.hex_e0.Thm_GlobalTheory_TwoPlaceIdem_exists_idem_half
-- name    : GlobalTheory.TwoPlaceIdem.exists_idem_half
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:36:32.993724+00:00
-- url     : https://prove2.me/theorems/26e00e55-c804-529f-b567-1bb376382d37
-- title:
--   Two Place Idem: exists idem half
-- statement:
--   The Two Place Idem construction uses the exists idem half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PlaceIdemEqSingle.lean#L59-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PlaceIdemEqSingle.lean#L59-L129

import Mathlib
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubMemOfMkEq
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_68.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdemEqSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum NumberField GlobalTheory.FinDecomp IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwoPlaceIdem
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.TwoPlaceIdem.exists_idem_half : ∀ (D : D7), ∃ e : AE D, e * e = e ∧ e * cA D e = 0 ∧ finPart D e ∈ intAE D ∧
    finPart D (cA D e) ∈ intAE D ∧ ∃ h : AE D, finPart D h ∈ intAE D ∧ 2 * h = 1 - e - cA D e := by sorry
