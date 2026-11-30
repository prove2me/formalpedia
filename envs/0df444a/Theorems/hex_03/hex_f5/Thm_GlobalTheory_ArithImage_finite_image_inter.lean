-- Prove2me | Theorems.hex_03.hex_f5.Thm_GlobalTheory_ArithImage_finite_image_inter
-- name    : GlobalTheory.ArithImage.finite_image_inter
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:27.593702+00:00
-- url     : https://prove2.me/theorems/03f59039-ac73-58b3-b257-08d80f765a70
-- title:
--   Arith Image: finite image inter
-- statement:
--   The Arith Image construction uses the finite image inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsDiscreteArithGroupImageRealUnitary.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsDiscreteArithGroupImageRealUnitary.lean#L65-L73

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDiscreteArithGroupImageRealUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.ArithImage
open GlobalTheory.PeterssonCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.ArithImage.finite_image_inter : ((image X : Set (RealGrp X)) ∩ smallSet X).Finite := by sorry
