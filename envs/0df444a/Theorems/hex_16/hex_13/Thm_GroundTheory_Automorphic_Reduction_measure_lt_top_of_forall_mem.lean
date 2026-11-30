-- Prove2me | Theorems.hex_16.hex_13.Thm_GroundTheory_Automorphic_Reduction_measure_lt_top_of_forall_mem
-- name    : GroundTheory.Automorphic.Reduction.measure_lt_top_of_forall_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:24.114607+00:00
-- url     : https://prove2.me/theorems/1613d118-de6e-5420-9e25-0d877058bff7
-- title:
--   Reduction: measure lt top of forall mem
-- statement:
--   The Reduction construction uses the measure lt top of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMeasure.lean#L93-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMeasure.lean#L93-L120

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_f2.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasurable
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory TopologicalSpace
open scoped NumberField.AdeleRing RestrictedProduct ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.Reduction.measure_lt_top_of_forall_mem {n : ℕ} (μ : Measure (AdelicGLn.AdelicGL K n))
    [μ.IsHaarMeasure] {E : Set (AdelicGLn.AdelicGL K n)}
    (S : ∀ w : InfinitePlace K, Set (GL (Fin n) w.Completion))
    (hS : ∀ w, (Measure.haar : Measure (GL (Fin n) w.Completion)) (S w) < ⊤)
    {F : Set (AdelicGLn.FiniteAdelicGL K n)} (hF : IsCompact F)
    (hE : ∀ g ∈ E, (∀ w, infAt w g ∈ S w) ∧ (AdelicGLn.prodEquiv K n g).2 ∈ F) : μ E < ⊤ := by sorry
