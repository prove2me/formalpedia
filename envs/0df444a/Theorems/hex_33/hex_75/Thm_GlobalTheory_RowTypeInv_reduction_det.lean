-- Prove2me | Theorems.hex_33.hex_75.Thm_GlobalTheory_RowTypeInv_reduction_det
-- name    : GlobalTheory.RowTypeInv.reduction_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:06:38.677757+00:00
-- url     : https://prove2.me/theorems/3375fe69-c95f-5daa-ab03-49973ce7202f
-- title:
--   Row Type Inv: reduction det
-- statement:
--   The Row Type Inv construction uses the reduction det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L96-L104

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.RowTypeInv.reduction_det {t : ℕ} (A : Matrix (Fin t) (Fin t) E) (hA : ∀ i j, IntAt P (A i j)) :
    redP P A.det = (Matrix.of fun i j => redP P (A i j)).det := by sorry
