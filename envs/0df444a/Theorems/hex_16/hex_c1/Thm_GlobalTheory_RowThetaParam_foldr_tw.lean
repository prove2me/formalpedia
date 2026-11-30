-- Prove2me | Theorems.hex_16.hex_c1.Thm_GlobalTheory_RowThetaParam_foldr_tw
-- name    : GlobalTheory.RowThetaParam.foldr_tw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:41:07.664982+00:00
-- url     : https://prove2.me/theorems/16c17485-e677-5991-80f5-0da9b0b0f9d6
-- title:
--   Row Theta Param: foldr tw
-- statement:
--   The Row Theta Param construction uses the foldr tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowParamOfThetaLiftBaseChange.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowParamOfThetaLiftBaseChange.lean#L48-L59

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowParamOfThetaLiftBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.RowThetaParam
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.RowThetaParam.foldr_tw (hLP : SumRepresentations.At.TieLP N A)
    (hC : ∀ w (a b c : A.LP w), A.lpSum a c = A.lpSum b c → a = b) {a : ℕ} (π : A.CG a) (χ : A.CG 1)
    (w : PlE H) {α : Type} (c : α → ℝ) (l : List α) :
    l.foldr (fun k acc => A.lpSum (A.lpTw (A.locG (A.tw π χ) w) (c k)) acc) (A.lpZero w) =
      A.lpChar (l.foldr (fun k acc => A.lpSum (A.lpTw (A.locG π w) (c k)) acc) (A.lpZero w))
        (A.locG χ w) := by sorry
