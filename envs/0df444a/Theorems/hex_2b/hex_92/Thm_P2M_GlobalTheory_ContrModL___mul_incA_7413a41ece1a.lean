-- Prove2me | Theorems.hex_2b.hex_92.Thm_P2M_GlobalTheory_ContrModL___mul_incA_7413a41ece1a
-- name    : P2M_GlobalTheory_ContrModL___mul_incA_7413a41ece1a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:03:14.776989+00:00
-- url     : https://prove2.me/theorems/2b927a78-de79-50b6-aa85-1f56dd2b4368
-- title:
--   P2 M Global Theory Contr Mod L   mul inc A 7413a41ece1a: P2 M Global Theory Contr Mod L   mul inc A 7413a41ece1a
-- statement:
--   The P2 M Global Theory Contr Mod L   mul inc A 7413a41ece1a construction uses the P2 M Global Theory Contr Mod L   mul inc A 7413a41ece1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselLineContractionThetaFunctionIsLocalModel.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselLineContractionThetaFunctionIsLocalModel.lean#L18-L23

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_7d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousKappa
import Definitions.hex_15.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionSuperpositionOrthogonalSlices
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineContractionThetaFunctionIsLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped Topology
open GlobalTheory GlobalTheory.ContrModL
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (p : Place D k)

theorem P2M_GlobalTheory_ContrModL___mul_incA_7413a41ece1a (x : k) (b : D.host.E) : p.ι x * incA D b = p.ι (x * p.pr b) := by sorry

alias «GlobalTheory».«ContrModL».«ι_mul_incA» := P2M_GlobalTheory_ContrModL___mul_incA_7413a41ece1a
