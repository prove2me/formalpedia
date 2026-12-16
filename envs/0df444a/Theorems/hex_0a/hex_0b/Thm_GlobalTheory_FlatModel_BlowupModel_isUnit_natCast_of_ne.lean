-- Prove2me | Theorems.hex_0a.hex_0b.Thm_GlobalTheory_FlatModel_BlowupModel_isUnit_natCast_of_ne
-- name    : GlobalTheory.FlatModel.BlowupModel.isUnit_natCast_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:25:46.03205+00:00
-- url     : https://prove2.me/theorems/0a0b5a7e-4ba9-5ca3-8bae-94cd1885750e
-- title:
--   Blowup Model: is Unit nat Cast of ne
-- statement:
--   The Blowup Model construction uses the is Unit nat Cast of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlowupNormalizationCartier.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlowupNormalizationCartier.lean#L24-L34

import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_1b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlowupNormalizationCartier
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
open GlobalTheory.FlatModel
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.BlowupModel

theorem GlobalTheory.FlatModel.BlowupModel.isUnit_natCast_of_ne {F : Type} [Field F] (V : ValuationSubring F) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (hV : (p : F) ∈ V.nonunits) : IsUnit (q : V) := by sorry
