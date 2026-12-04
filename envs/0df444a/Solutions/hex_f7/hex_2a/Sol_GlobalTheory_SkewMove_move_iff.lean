-- Prove2me | solution 1 for GlobalTheory.SkewMove.move_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:57:53.477655+00:00
-- url     : https://prove2.me/submissions/dd001d60-0bc5-4e86-aefa-ee661af0fd25

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_53.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewL
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SkewMove
variable {D : D7}
namespace GlobalTheory.SkewMove
theorem _root_.solution {R : Type*} [CommRing R] (S : Subring R) {e y yi Y Yi T : R} (heS : e ∈ S) (he : e * e = e)
    (hyy : y * yi = 1) (hY : Y * Yi = 1) (hA : e * Y * yi ∈ S) (hB : e * y * Yi ∈ S) :
    ((1 - e) * yi + e) * ((1 - e) * Y + e) * T ∈ S ↔ Y * yi * T ∈ S := by
  have e1 : ((1 - e) * yi + e) * ((1 - e) * Y + e) * T = (1 - e) * (Y * yi * T) + e * T := by
    linear_combination (yi * Y - yi - Y + 1) * T * he
  have e2 : e * T = (e * y * Yi) * (Y * yi * T) := by
    linear_combination (-(e * T * Y * Yi)) * hyy - e * T * hY
  have h1e : 1 - e ∈ S := sub_mem (one_mem _) heS
  rw [e1]
  constructor
  · intro h
    have e3 : Y * yi * T = (1 - e) * ((1 - e) * (Y * yi * T) + e * T) +
        (e * Y * yi) * ((1 - e) * (Y * yi * T) + e * T) := by
      linear_combination (T + Y * yi * (Y * yi * T) - 2 * (Y * yi * T)) * he
    rw [e3]
    exact add_mem (mul_mem h1e h) (mul_mem hA h)
  · intro h
    rw [e2]
    exact add_mem (mul_mem h1e h) (mul_mem hB h)
end GlobalTheory.SkewMove
