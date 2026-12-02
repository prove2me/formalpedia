-- Prove2me | Theorems.hex_2d.hex_6e.Thm_GlobalTheory_Proof_ColumnWeightComparison_colGe0_of_colGeTw
-- name    : GlobalTheory.Proof.ColumnWeightComparison.colGe0_of_colGeTw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:44:18.955386+00:00
-- url     : https://prove2.me/theorems/2d6edf0e-6ad4-5116-ba30-8f901b4dd93f
-- title:
--   Column Weight Comparison: col Ge0 of col Ge Tw
-- statement:
--   The Column Weight Comparison construction uses the col Ge0 of col Ge Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnWeightComparison.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnWeightComparison.lean#L25-L35

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_8b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeValuationBound
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnWeightComparison
import Theorems.hex_05.hex_f3.Thm_GlobalTheory_Proof_LatticeValuationBound_colGe0_of_colGeTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ColumnWeightComparison

theorem GlobalTheory.Proof.ColumnWeightComparison.colGe0_of_colGeTw {D : D7} (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (x : ((D.fm u).lat 0).V) (s : ℝ) (h0 : Tw.e0 u D.what₂.mu0 = Tw.eMu0 u 0 (Nat.zero_le _))
    (h : WeilJacquetShalikaLaw.ColGeTw Tw u D.what₂.mu0 w x s) : WeilJacquetShalikaLaw.ColGe0 D u w x s := by sorry
