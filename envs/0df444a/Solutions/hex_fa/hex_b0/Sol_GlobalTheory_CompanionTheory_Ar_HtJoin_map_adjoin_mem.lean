-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.map_adjoin_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:50:02.716803+00:00
-- url     : https://prove2.me/submissions/9338b16a-820b-4127-8782-37d4ab9604c7

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {X Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution (i : Ω →+* Ω') (R : Subring Ω') {S : Set Ω} (h : ∀ a ∈ S, i a ∈ R) :
    ∀ a ∈ Algebra.adjoin ℤ S, i a ∈ R := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap n => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
end GlobalTheory.CompanionTheory.Ar.HtJoin
