-- Prove2me | Theorems.hex_17.hex_10.Thm_GlobalTheory_Desc_GaussPt_gaussAt_of_dvd
-- name    : GlobalTheory.Desc.GaussPt.gaussAt_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:34:38.391594+00:00
-- url     : https://prove2.me/theorems/1710d6e2-2d67-5f06-a88d-c003d2ba26bf
-- title:
--   Gauss Pt: gauss At of dvd
-- statement:
--   The Gauss Pt construction uses the gauss At of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussPropertyCodimOneChartHeightOnePrime.lean#L20-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussPropertyCodimOneChartHeightOnePrime.lean#L20-L67

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_69.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightLeOneOfFlat
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtCompAlg
import Definitions.hex_32.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnOfPreimageMemSpanBy
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
import Definitions.hex_0c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtHeightOneVerticalPointStatement
import Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIndepDenom
import Definitions.hex_e5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjointStatement
import Definitions.hex_90.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertyCodimOneChartHeightOnePrime
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option autoImplicit false
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussPt

theorem GlobalTheory.Desc.GaussPt.gaussAt_of_dvd {D F F' : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Field F]
    [Field F'] {c : D →+* F'} {θ : F →+* F'} {ϖ : D} (hϖ : Irreducible ϖ) {W : Set F}
    {W' : Set F'} (h0 : (0 : F') ∈ W') (hadd : ∀ u ∈ W', ∀ v ∈ W', u + v ∈ W')
    (hsm : ∀ r, ∀ u ∈ W', c r * u ∈ W') (hθ : ∀ u ∈ W, θ u ∈ W')
    (den : ∀ u : F, ∃ d : D, d ≠ 0 ∧ c d * θ u ∈ θ '' W)
    (key : ∀ w ∈ W', c ϖ * w ∈ spanBy c (θ '' W) → w ∈ spanBy c (θ '' W)) :
    GaussAt c (maximalIdeal D) θ W W' := by sorry
