-- Prove2me | solution 1 for GlobalTheory.CM.LatModel.exists_cmLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:47:35.113526+00:00
-- url     : https://prove2.me/submissions/10b5f380-63e2-4e50-828a-005156e15d1a

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_CM_LatModel_exists_datum
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_CM_CyclotomicTwentyEight_exists_datum
import Theorems.hex_1e.hex_58.Thm_GlobalTheory_PeriodDatum_exists_datum
import Theorems.hex_f9.hex_e4.Thm_GlobalTheory_PeriodNonempty_exists_isPeriod
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum
import Theorems.hex_80.hex_57.Thm_GlobalTheory_PureTypeModel_exists_isTypeFn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LatModel
namespace GlobalTheory.CM.LatModel
theorem _root_.solution : ∃ (D : Datum host) (g : ℕ) (ty : Fin g → (CyclotomicFieldTwentyEight →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ))
    (hP : IsPeriod D ty Pe) (Z : CMLat hP 1 0), D.p = 1 ∧ D.q = 0 ∧ Nontrivial D.La ∧
      ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1 := by
  obtain ⟨D, hp, hq⟩ := exists_datum
  obtain ⟨g, ty, hty⟩ := PureTypeModel.exists_isTypeFn host 1 0
  obtain ⟨Pe, hP⟩ := PeriodNonempty.exists_isPeriod CyclotomicFieldTwentyEight host D g ty (by rw [hp, hq]; exact hty)
  refine ⟨D, g, ty, Pe, hP, selfLat hp hq hP hty, hp, hq, ?_, fun j => ?_⟩
  · refine Module.nontrivial_of_finrank_pos (R := 𝓞 CyclotomicFieldTwentyEight) ?_
    rw [D.rank, hp]; omega
  · rcases j with j | j
    · exact ⟨fun _ _ h => h, rfl⟩
    · exact j.elim0
end GlobalTheory.CM.LatModel
