-- Prove2me | Theorems.hex_30.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_congr__baa97c1bc6f6
-- name    : P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_congr__baa97c1bc6f6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:30.595803+00:00
-- url     : https://prove2.me/theorems/30bd9367-1b17-4251-9c3f-c9ea9c366a13
-- title:
--   P2 M Global Theory Companion Theory Unit FL unit Fn congr  baa97c1bc6f6: P2 M Global Theory Companion Theory Unit FL unit Fn congr  baa97c1bc6f6
-- statement:
--   The P2 M Global Theory Companion Theory Unit FL unit Fn congr  baa97c1bc6f6 construction uses the P2 M Global Theory Companion Theory Unit FL unit Fn congr  baa97c1bc6f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L340-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L340-L345

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]

theorem P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_congr__baa97c1bc6f6 {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} {x y : GL (Fin n) F}
    (h : x ∈ unitGL (n := Fin n) F ↔ y ∈ unitGL (n := Fin n) F) :
    unitFn (n := Fin n) F x = unitFn (n := Fin n) F y := by sorry

alias «GlobalTheory».«CompanionTheory».«UnitFL».«unitFn_congr'» := P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_congr__baa97c1bc6f6
