-- Prove2me | Theorems.hex_29.hex_73.Thm_GlobalTheory_CorankOneNormal_exists_modification_sections
-- name    : GlobalTheory.CorankOneNormal.exists_modification_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:16:19.467543+00:00
-- url     : https://prove2.me/theorems/29734918-7790-5ec9-8a93-ef13d58410ca
-- title:
--   Corank One Normal: exists modification sections
-- statement:
--   The Corank One Normal construction uses the exists modification sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelNonvanishingWeights.lean#L20-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelNonvanishingWeights.lean#L20-L99

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Definitions.hex_32.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalisedGraphClosure
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
import Theorems.hex_43.hex_03.Thm_GlobalTheory_CorankOne_exists_modification_sections
import Theorems.hex_78.hex_6c.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_fnOf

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier
open GlobalTheory.TrueGeo.SmallSec (fnMap fnMap_fnOf)
open GlobalTheory GlobalTheory.CorankOneNormal

theorem GlobalTheory.CorankOneNormal.exists_modification_sections {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (B : GlobalTheory.Vert.Model O) [hn : GlobalTheory.IsNormalScheme B.X] {U : B.X.Opens} (hU : genericPoint B.X ∈ U) {N : ℕ}
    (r : Fin (N + 1) → Γ(B.X, U)) (i₀ : Fin (N + 1)) (hr : r i₀ = 1) :
    ∃ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (hη : f.f (genericPoint B'.X) = genericPoint B.X),
      GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ ∀ y : B'.X, ∃ i, fnOf U hU (r i) ≠ 0 ∧ ∀ j, ∃ g, RegAt y g ∧
        g * fnMap f.f (specializes_of_eq hη) (fnOf U hU (r i)) = fnMap f.f (specializes_of_eq hη) (fnOf U hU (r j)) := by sorry
