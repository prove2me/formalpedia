-- Prove2me | Theorems.hex_1a.hex_08.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_bound_of_chart_07a9104845d8
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_bound_of_chart_07a9104845d8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T15:28:49.368305+00:00
-- url     : https://prove2.me/theorems/1a08c388-6bab-5ed9-9a14-f4075069255f
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Small Sections Equivalence bound of chart 07a9104845d8: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Clos
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Small Sections Equivalence bound of chart 07a9104845d8 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Small Sections Equivalence bound of chart 07a9104845d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/MemChartRingZOfMemChartRing.lean#L176-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/MemChartRingZOfMemChartRing.lean#L176-L202

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_56.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PChartLatSection
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_91.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_MemChartRingZOfMemChartRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ chartLat)
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSectionsEquivalence
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_bound_of_chart_07a9104845d8 {P : ArithVariety n} {D : Heights.AddBlockData P} {d : ι → ℕ}
    {g : ((k : ι) → Fin (n k + 1)) → Fin (D.size + 1) → MvPolynomial (Coord n) ℤ}
    (h : D.IsFormSystem d g) {F : MvPolynomial (Fin (D.size + 1)) ℤ} {τ : ℕ}
    (hF : F.IsHomogeneous τ) (N : HermLine n)
    (hb : ∀ c, P.IsLive c → ∀ z ∈ P.points ℂ,
      ‖evalCone z (aeval (g c) F)‖ ≤ ‖evalCone z (chartMonomial c d ^ τ)‖ * N.metric z ^ τ)
    {p q : MvPolynomial (Coord n) ℤ} (hpq : P.mkF p = aeval D.elt F * P.mkF q) :
    ∀ z ∈ P.points ℂ, ‖evalCone z p‖ ≤ ‖evalCone z q‖ * N.metric z ^ τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«SmallSectionsEquivalence».«bound_of_chart» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_bound_of_chart_07a9104845d8
