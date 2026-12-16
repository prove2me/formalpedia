-- Prove2me | solution 1 for GlobalTheory.SlopeRec.facOf_good_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:25.424849+00:00
-- url     : https://prove2.me/submissions/70322d16-3748-4fd8-8a7e-666f534c7c6a

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Theorems.hex_fc.hex_ab.Thm_GlobalTheory_SlopeRec_LiftData_good_bad_eq
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_20.hex_9a.Thm_GlobalTheory_SlopeRec_facWith_bad
import Theorems.hex_02.hex_31.Thm_GlobalTheory_SlopeRec_facWith_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
variable {T : CoreJ D} (h : T.Q.Pins) {i : Fin D.R.m} (Y : LiftData T i) [StarRing Y.c.F] (CI C2 : ℝ)
namespace GlobalTheory.SlopeRec
theorem _root_.solution (hG : HasGram (nrmAt Y.U Y.dict (gKap T.Q ((i : ℕ) + 1))))
    (hK : KeepsCusp Y.U (gKap T.Q ((i : ℕ) + 1))) (he : IsIdempotentElem (goodIdemTw Y.om i)) :
    (facOf Q h Y CI C2).good = latCo (nrmAt Y.U Y.dict (gKap T.Q ((i : ℕ) + 1)))
        (latGood Y.typeLevel Y.fr Y.U _ Y.ψ Y.om i) ∧
      (facOf Q h Y CI C2).bad = latCo (nrmAt Y.U Y.dict (gKap T.Q ((i : ℕ) + 1)))
        (latBad Y.typeLevel Y.fr Y.U _ Y.ψ Y.om i) := by
  rw [← (Y.good_bad_eq h hK he).1, ← (Y.good_bad_eq h hK he).2]
  exact ⟨facWith_good Q h _ CI C2 _ _ _ _ _ _ hG, facWith_bad Q h _ CI C2 _ _ _ _ _ _ hG⟩
end GlobalTheory.SlopeRec
