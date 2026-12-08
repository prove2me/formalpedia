-- Prove2me | Theorems.hex_39.hex_7b.Thm_P2M_GlobalTheory_FinPl_LeviUnitK_adj_apply__e03fa7096fbd
-- name    : P2M_GlobalTheory_FinPl_LeviUnitK_adj_apply__e03fa7096fbd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:05:26.954349+00:00
-- url     : https://prove2.me/theorems/397bfd3b-b3c7-5e9c-a3ee-2dee74504888
-- title:
--   P2 M Global Theory Fin Pl Levi Unit K adj apply  e03fa7096fbd: P2 M Global Theory Fin Pl Levi Unit K adj apply  e03fa7096fbd
-- statement:
--   The P2 M Global Theory Fin Pl Levi Unit K adj apply  e03fa7096fbd construction uses the P2 M Global Theory Fin Pl Levi Unit K adj apply  e03fa7096fbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittLeviDiagonalMemLatticeStabilizerOfUnits.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittLeviDiagonalMemLatticeStabilizerOfUnits.lean#L58-L58

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_70.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeIndicatorOnSplitHalfEqHalfIndicator
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_25.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittLeviDiagonalMemLatticeStabilizerOfUnits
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LeviUnitK
variable {D : D7}

theorem P2M_GlobalTheory_FinPl_LeviUnitK_adj_apply__e03fa7096fbd {m n : ℕ} (x : Mx D m n) (i : Fin n) (j : Fin m) : GlobalTheory.MixModel.adj x i j = cA D (x j i) := by sorry

alias «GlobalTheory».«FinPl».«LeviUnitK».«adj_apply'» := P2M_GlobalTheory_FinPl_LeviUnitK_adj_apply__e03fa7096fbd
