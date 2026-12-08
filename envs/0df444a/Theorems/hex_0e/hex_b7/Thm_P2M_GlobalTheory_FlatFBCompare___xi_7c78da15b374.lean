-- Prove2me | Theorems.hex_0e.hex_b7.Thm_P2M_GlobalTheory_FlatFBCompare___xi_7c78da15b374
-- name    : P2M_GlobalTheory_FlatFBCompare___xi_7c78da15b374
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:38:52.487483+00:00
-- url     : https://prove2.me/theorems/0eb7f5e8-1545-525a-a61f-ab811b1c36e9
-- title:
--   P2 M Global Theory Flat FBCompare   xi 7c78da15b374: P2 M Global Theory Flat FBCompare   xi 7c78da15b374
-- statement:
--   The P2 M Global Theory Flat FBCompare   xi 7c78da15b374 construction uses the P2 M Global Theory Flat FBCompare   xi 7c78da15b374 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselWittDecomposition.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselWittDecomposition.lean#L79-L82

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_79.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_ModelFrames
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Definitions.hex_07.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsPreserveSchwartzBruhatAndSurjective
import Definitions.hex_26.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrixStatement
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceEqSumLocalTracesAbovePrime
import Definitions.hex_0b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselWittDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel Filter Topology
open GlobalTheory.LocMod GlobalTheory.LocMod.Witness GlobalTheory.IndefiniteRowSideFullHecke.ModelFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatFBCompare
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y Y' Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]
  [Fintype Z'] [DecidableEq Z'] {S T : HSp D}

theorem P2M_GlobalTheory_FlatFBCompare___xi_7c78da15b374 (p : Place D k) (x : k) : p.ι (p.xi * x) = incA D D.host.xi0 * p.ι x := by sorry

alias «GlobalTheory».«FlatFBCompare».«ι_xi» := P2M_GlobalTheory_FlatFBCompare___xi_7c78da15b374
