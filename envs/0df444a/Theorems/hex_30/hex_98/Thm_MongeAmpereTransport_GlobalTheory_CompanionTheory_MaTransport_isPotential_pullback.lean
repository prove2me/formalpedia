-- Prove2me | Theorems.hex_30.hex_98.Thm_MongeAmpereTransport_GlobalTheory_CompanionTheory_MaTransport_isPotential_pullback
-- name    : MongeAmpereTransport.GlobalTheory.CompanionTheory.MaTransport.isPotential_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:02:38.855368+00:00
-- url     : https://prove2.me/theorems/3098058c-ad05-51d3-9ace-7de81e991b47
-- title:
--   Ma Transport: is Potential pullback
-- statement:
--   The Ma Transport construction uses the is Potential pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereIntegralInvariantHomeomorphTransport.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereIntegralInvariantHomeomorphTransport.lean#L30-L37

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_52.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntegralInvariantHomeomorphTransport
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MongeAmpereTransport
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option autoImplicit false
noncomputable section
open MongeAmpereTransport.GlobalTheory MongeAmpereTransport.GlobalTheory.CompanionTheory MongeAmpereTransport.GlobalTheory.CompanionTheory.MaTransport
variable {e : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

theorem MongeAmpereTransport.GlobalTheory.CompanionTheory.MaTransport.isPotential_pullback (A : FinHolAtlas e X) (h : X ≃ₜ X') {Q : LocPot X'}
    (hQ : IsPotential (tAtlas A h) Q) : IsPotential A (Q.pullback h h.continuous) := by sorry
