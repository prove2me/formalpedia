-- Prove2me | Theorems.hex_2f.hex_cc.Thm_GlobalTheory_GaussMean_OneVec_sd_of_herm
-- name    : GlobalTheory.GaussMean.OneVec.sd_of_herm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:47:06.760617+00:00
-- url     : https://prove2.me/theorems/2fccbfd6-8bd0-54f6-84f0-df24c1a4fb86
-- title:
--   One Vec: sd of herm
-- statement:
--   The One Vec construction uses the sd of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L307-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L307-L317

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R]
  [BorelSpace R]

theorem GlobalTheory.GaussMean.OneVec.sd_of_herm (h : IsCMExt F E σ) {ψ : R → ℂ} {ν : Measure (HermR R σ 1)} (hν : SdHerm F E σ R ψ 1 ν) :
    SelfDual (ν.map (hermOne R h).symm) (fun s t => ψ (s * t)) := by sorry
