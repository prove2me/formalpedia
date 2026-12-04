-- Prove2me | Theorems.hex_01.hex_16.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_isometric_of_genTriv
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.isometric_of_genTriv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:12.400629+00:00
-- url     : https://prove2.me/theorems/0116c230-ddbb-53fe-8e4c-38d8c5271bab
-- title:
--   Frame Height Scaling: isometric of gen Triv
-- statement:
--   The Frame Height Scaling construction uses the isometric of gen Triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfB.lean#L149-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfB.lean#L149-L196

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

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.isometric_of_genTriv (M : RatModel o Ω) (L L' : HermLB M.s) (e : L.B.ι → Ω) (e' : L'.B.ι → Ω)
    (he : M.GenTriv L.B e) (he' : M.GenTriv L'.B e')
    (h1 : ∀ a b, ∀ z ∈ L'.B.U a ⊓ L.B.U b, e b / e' a ∈ M.O z)
    (h2 : ∀ a b, ∀ z ∈ L'.B.U a ⊓ L.B.U b, (e b / e' a)⁻¹ ∈ M.O z)
    (hφ : ∀ (σ : o →+* ℂ) a b (y : CxPts M.s σ), y ∈ ptsIn M.s σ (L'.B.U a) → y ∈ ptsIn M.s σ (L.B.U b) →
      (L'.φ σ).φ a y = (L.φ σ).φ b y + Real.log (‖M.val y.1 (e b / e' a)‖ ^ 2)) : L.Isometric L' := by sorry
