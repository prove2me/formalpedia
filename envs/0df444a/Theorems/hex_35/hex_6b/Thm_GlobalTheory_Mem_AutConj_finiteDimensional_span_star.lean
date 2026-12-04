-- Prove2me | Theorems.hex_35.hex_6b.Thm_GlobalTheory_Mem_AutConj_finiteDimensional_span_star
-- name    : GlobalTheory.Mem.AutConj.finiteDimensional_span_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:09:48.479662+00:00
-- url     : https://prove2.me/theorems/356b4e75-ef2e-56b5-b0a4-ba2a80db90fd
-- title:
--   Aut Conj: finite Dimensional span star
-- statement:
--   The Aut Conj construction uses the finite Dimensional span star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAutomorphicFunctionStar.lean#L91-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAutomorphicFunctionStar.lean#L91-L104

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AutConj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.SmoothForms
variable {D : D7} {θ : InfF D} {V : HSp D}

theorem GlobalTheory.Mem.AutConj.finiteDimensional_span_star {G : Type} {S S' : Set (G → ℂ)} (h : FiniteDimensional ℂ (Submodule.span ℂ S))
    (hs : ∀ f ∈ S', star f ∈ S) : FiniteDimensional ℂ (Submodule.span ℂ S') := by sorry
