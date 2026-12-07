-- Prove2me | Theorems.hex_01.hex_5d.Thm_P2M_GlobalTheory_IwaDecomp_intAt_add__abdd9848f616
-- name    : P2M_GlobalTheory_IwaDecomp_intAt_add__abdd9848f616
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:14:50.99009+00:00
-- url     : https://prove2.me/theorems/015daf49-6f13-5599-beae-5f8164ed96f3
-- title:
--   P2 M Global Theory Iwa Decomp int At add  abdd9848f616: P2 M Global Theory Iwa Decomp int At add  abdd9848f616
-- statement:
--   The P2 M Global Theory Iwa Decomp int At add  abdd9848f616 construction uses the P2 M Global Theory Iwa Decomp int At add  abdd9848f616 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L21-L23

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaDecomp
variable {D : D7}

theorem P2M_GlobalTheory_IwaDecomp_intAt_add__abdd9848f616 {v : Pl D} {a b : AE D} (ha : a ∈ intAt D (· = v)) (hb : b ∈ intAt D (· = v)) :
    a + b ∈ intAt D (· = v) := by sorry

alias «GlobalTheory».«IwaDecomp».«intAt_add'» := P2M_GlobalTheory_IwaDecomp_intAt_add__abdd9848f616
