-- Prove2me | Theorems.hex_0f.hex_65.Thm_P2M_GlobalTheory_DualPairCompare_suppAt_iff__9891bd7a65f9
-- name    : P2M_GlobalTheory_DualPairCompare_suppAt_iff__9891bd7a65f9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:10:18.353404+00:00
-- url     : https://prove2.me/theorems/0f65801d-d0b0-55f3-8d52-da206f89b9b7
-- title:
--   P2 M Global Theory Dual Pair Compare supp At iff  9891bd7a65f9: P2 M Global Theory Dual Pair Compare supp At iff  9891bd7a65f9
-- statement:
--   The P2 M Global Theory Dual Pair Compare supp At iff  9891bd7a65f9 construction uses the P2 M Global Theory Dual Pair Compare supp At iff  9891bd7a65f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/StdCharIffInt.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/StdCharIffInt.lean#L46-L47

import Mathlib
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_5c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_StdCharIffInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke

theorem P2M_GlobalTheory_DualPairCompare_suppAt_iff__9891bd7a65f9 (e : AE D) (V : HSp D) (g : GA D V) : SuppAt e V g ↔ HeisenbergWeilMatrices.IsAt (e + HeisenbergWeilMatrices.cj D e) g := by sorry

alias «GlobalTheory».«DualPairCompare».«suppAt_iff'» := P2M_GlobalTheory_DualPairCompare_suppAt_iff__9891bd7a65f9
