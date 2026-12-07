-- Prove2me | Theorems.hex_41.hex_53.Thm_GlobalTheory_PointsDetectAlg_core
-- name    : GlobalTheory.PointsDetectAlg.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:01:26.742243+00:00
-- url     : https://prove2.me/theorems/4153c0be-8494-57e0-8a10-46ce52e5f8c0
-- title:
--   Points Detect Alg: core
-- statement:
--   The Points Detect Alg construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Detects.lean#L18-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Detects.lean#L18-L96

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EvLawsGenFrNonemptyComp
import Definitions.hex_9b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicIntegerPointOfFiniteExtensionStatement
import Definitions.hex_95.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightSectionEqZeroOfVanishingFiniteExtensionsStatement
import Definitions.hex_9e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumMulEmbeddingsEqZeroStatement
import Definitions.hex_62.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearRelationDescendBaseFieldStatement
import Definitions.hex_0e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Detects
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core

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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
open GlobalTheory GlobalTheory.PointsDetectAlg

theorem GlobalTheory.PointsDetectAlg.core {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
    {Xo : Moduli Dw l} {c : Coeff l} {p : ℕ} [Fact p.Prime] (φ : c.F →+* ℂ_[p]) (hI : IntAll Xo c)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) {ι : Type} [Fintype ι] (g : ι → Rul Xo c) (hg : ∀ s, g s ∈ sec Xo c a n)
    (hli : LinearIndependent c.F g) (w : ι → ℂ_[p])
    (hw : ∀ z : PtC Xo c φ, ∑ s, w s * valC z.1 (g s) = 0) : w = 0 := by sorry
