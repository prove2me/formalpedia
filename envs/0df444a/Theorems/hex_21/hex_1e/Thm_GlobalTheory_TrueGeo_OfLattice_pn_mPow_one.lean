-- Prove2me | Theorems.hex_21.hex_1e.Thm_GlobalTheory_TrueGeo_OfLattice_pn_mPow_one
-- name    : GlobalTheory.TrueGeo.OfLattice.pn_mPow_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:51:41.751881+00:00
-- url     : https://prove2.me/theorems/211e4256-96f7-58d3-bcd1-59b934addcf5
-- title:
--   Of Lattice: pn m Pow one
-- statement:
--   The Of Lattice construction uses the pn m Pow one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfIsGenerated.lean#L330-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfIsGenerated.lean#L330-L341

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow
import Theorems.hex_57.hex_16.Thm_GlobalTheory_TrueGeo_OfModel_pn_mPow_one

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfLattice
variable {F : Type} [Field F] [NumberField F]
variable [StarRing F]
omit [StarRing F]

theorem GlobalTheory.TrueGeo.OfLattice.pn_mPow_one (C : CxSt F) {Y : Var F} (σ : F →+* ℂ) {Δ : Y.Dv} (m : C.Met Y σ Δ) (y : Pts Y σ) {g : Y.Fnˣ}
    (h₁ : Δ.IsEqn (under y) g) {f : Y.Fn} (hf : (1 • Δ).RegularAt (under y) f) :
    C.pn Y σ _ (C.mPow Y σ Δ 1 m) (C.cx Y σ f) y =
      ‖ratVal (f * (g : Y.Fn)) y‖ ^ 2 * C.pn Y σ Δ m (C.cx Y σ (g : Y.Fn)⁻¹) y := by sorry
