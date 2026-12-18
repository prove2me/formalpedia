-- Prove2me | Theorems.hex_08.hex_9b.Thm_GlobalTheory_GenModel_exists_normal_common
-- name    : GlobalTheory.GenModel.exists_normal_common
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:34:58.782788+00:00
-- url     : https://prove2.me/theorems/089bb73b-7ae9-595b-b158-2e9cafdfca70
-- title:
--   Gen Model: exists normal common
-- statement:
--   The Gen Model construction uses the exists normal common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelForRootMetrics.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelForRootMetrics.lean#L19-L38

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmEx
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisorStatement
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmoothStatement
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetryStatement
import Definitions.hex_3a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullbackStatement
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPowStatement
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationInvariant
import Definitions.hex_c4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonRefinementModels
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_73.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetrics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.GenModel

theorem GlobalTheory.GenModel.exists_normal_common {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {ι : Type} [Fintype ι]
    [Nonempty ι] (A : ι → Adl C Y)
    (h : ∀ i, ∃ (M : TrueGeo.Model Y) (L : HermLB M.p) (m : ℕ+), (A i).Induced M L m 0) :
    ∃ (M : TrueGeo.Model Y) (_ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.X) (L : ι → HermLB M.p) (m : ℕ+),
      ∀ i, (A i).Induced M (L i) m 0 := by sorry
