-- Prove2me | Theorems.hex_0c.hex_27.Thm_Formalism_MainNotions_LeviCoordinates_pj_PxP
-- name    : Formalism.MainNotions.LeviCoordinates.pj_PxP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:13.766676+00:00
-- url     : https://prove2.me/theorems/0c275e96-06f8-590c-be0a-500c6254264c
-- title:
--   Levi Coordinates: pj Px P
-- statement:
--   The Levi Coordinates construction uses the pj Px P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjStarProj.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjStarProj.lean#L18-L45

import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [CompleteSpace Hp]

theorem Formalism.MainNotions.LeviCoordinates.pj_PxP [μ.IsMulLeftInvariant] [SigmaFinite μ] (φ : G → ℂ) (hφc : Continuous φ) (hφi : Integrable φ μ)
    (x : G) (c : ℂ) (hB : ∀ y : G, ∫ g, φ g * φ (x⁻¹ * g⁻¹ * y) ∂μ = c * φ y)
    (π : G →* (Hp →L[ℂ] Hp)) (hU : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x)
    (P : Hp →L[ℂ] Hp) (hP : IsOpIntA μ π φ P) : P ∘L π x ∘L P = c • P := by sorry
