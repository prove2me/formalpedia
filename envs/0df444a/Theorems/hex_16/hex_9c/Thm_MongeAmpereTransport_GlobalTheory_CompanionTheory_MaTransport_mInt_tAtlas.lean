-- Prove2me | Theorems.hex_16.hex_9c.Thm_MongeAmpereTransport_GlobalTheory_CompanionTheory_MaTransport_mInt_tAtlas
-- name    : MongeAmpereTransport.GlobalTheory.CompanionTheory.MaTransport.mInt_tAtlas
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:58:47.848907+00:00
-- url     : https://prove2.me/theorems/169cd794-c9c5-5335-ad54-1db55e2d7d61
-- title:
--   Ma Transport: m Int t Atlas
-- statement:
--   The Ma Transport construction uses the m Int t Atlas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereIntegralInvariantHomeomorphTransport.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereIntegralInvariantHomeomorphTransport.lean#L50-L60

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

theorem MongeAmpereTransport.GlobalTheory.CompanionTheory.MaTransport.mInt_tAtlas (e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] [CompactSpace X]
    [T2Space X] [CompactSpace X'] [T2Space X'] (A : FinHolAtlas e X) (h : X ≃ₜ X')
    (Φ : Fin e → LocPot X') (g : X' → ℝ) (hΦ : ∀ i, IsPotential (tAtlas A h) (Φ i))
    (hg : Continuous g) :
    mInt (tAtlas A h) Φ g = mInt A (fun i => (Φ i).pullback h h.continuous) (g ∘ h) := by sorry
