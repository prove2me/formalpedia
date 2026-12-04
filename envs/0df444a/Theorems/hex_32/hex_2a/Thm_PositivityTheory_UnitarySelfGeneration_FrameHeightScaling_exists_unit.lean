-- Prove2me | Theorems.hex_32.hex_2a.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_exists_unit
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.exists_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:26.193603+00:00
-- url     : https://prove2.me/theorems/322aa297-4043-565d-80be-a75da2b945d8
-- title:
--   Frame Height Scaling: exists unit
-- statement:
--   The Frame Height Scaling construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfB.lean#L284-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfB.lean#L284-L317

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatios
import Definitions.hex_d9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullback
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
import Definitions.hex_cc.hex_f9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfB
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.exists_unit {M : RatModel o Ω} {H : LB M.Z} {e : H.ι → Ω} (he : M.GenTriv H e) {m : ℕ}
    {s : Fin m → H.Sec} {t : Fin m → Ω} (hv : ∀ k, M.HasVal e (s k) (t k)) (hs : ⨆ k, nonzeroLocus (s k) = ⊤)
    (i : H.ι) (z : M.Z) (hz : z ∈ H.U i) : ∃ k, t k ≠ 0 ∧ e i / t k ∈ M.O z := by sorry
