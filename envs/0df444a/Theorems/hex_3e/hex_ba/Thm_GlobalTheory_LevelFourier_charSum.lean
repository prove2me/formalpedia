-- Prove2me | Theorems.hex_3e.hex_ba.Thm_GlobalTheory_LevelFourier_charSum
-- name    : GlobalTheory.LevelFourier.charSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:26:47.116131+00:00
-- url     : https://prove2.me/theorems/3ebabe98-f3a6-5428-86d6-844ba639a20d
-- title:
--   Level Fourier: char Sum
-- statement:
--   The Level Fourier construction uses the char Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VacuumPairUniformLevelBound.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VacuumPairUniformLevelBound.lean#L20-L34

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_56.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerImagesOrthogonalDisjointSplitSupport
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_90.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumPairUniformLevelBound
import Theorems.hex_3f.hex_4e.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_charSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelFourier

theorem GlobalTheory.LevelFourier.charSum (M K : ℕ) (hM : M ≠ 0) (z : Fin K → ℂ) (hz : ∀ i, z i ^ M = 1) :
    ∑ c : Fin K → Fin M, ∏ i, z i ^ (c i : ℕ) = if ∀ i, z i = 1 then (M : ℂ) ^ K else 0 := by sorry
