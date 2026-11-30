-- Prove2me | solution 1 for Formalism.MainNotions.DIV.theta_field_admissible_family_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:58:23.469115+00:00
-- url     : https://prove2.me/submissions/d278a3c1-6168-43ca-ace1-433ccb475d42

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_b4.hex_94.Thm_Formalism_MainNotions_DIV_theta_field_admissible_of_jet
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Y : sizeConstantAtParamsWeight.LocF Fm)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (PF : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ModuliIntegralCharts.Prov (Fm.D x i))
    (T : ∀ x (h1 : Fm.x1 < x) (i : Fm.Ix x), TieJet (Y.lo x h1 i) (PF x h1 i)) (ka CP AP Crr : ℝ) (hR : 2 ≤ Crr) (hC : 16 ≤ CP)
    (hA : 7 ≤ AP) (s66 : ModuliIntegralCharts.FamilyPacketImplication Fm PF ka) (a66 : ∀ x hx i, ModuliIntegralCharts.admitted (Fm.D x i) (PF x hx i))
    (hr : ∃ x0 : ℝ, ∀ x (h1 : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, FieldSizeClauses (Fm.L x i) (Y.lo x h1 i) CP AP Crr) :
    ∃ x0 : ℝ, ∀ x (h1 : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      sizeConstantAtParamsWeight.adm5 (Fm.D x i) (Fm.L x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) CP AP Crr := by
  obtain ⟨x0, h0⟩ := hr
  exact ⟨x0, fun x h1 hx i => theta_field_admissible_of_jet (Fm.L x i) (Y.lo x h1 i) (T x h1 i) CP AP Crr hR hC hA
    (s66 a66 x h1 i).1.2.2.2.2.2.2.2.1 (h0 x h1 hx i)⟩
end Formalism.MainNotions.DIV
