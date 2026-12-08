-- Prove2me | Theorems.hex_1e.hex_53.Thm_GlobalTheory_FinPl_LeviUnitK_inv_offdiag
-- name    : GlobalTheory.FinPl.LeviUnitK.inv_offdiag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:04:55.718721+00:00
-- url     : https://prove2.me/theorems/1e538dcc-f9ad-5359-8007-98ca74c10f6a
-- title:
--   Levi Unit K: inv offdiag
-- statement:
--   The Levi Unit K construction uses the inv offdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittLeviDiagonalMemLatticeStabilizerOfUnits.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittLeviDiagonalMemLatticeStabilizerOfUnits.lean#L40-L50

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

theorem GlobalTheory.FinPl.LeviUnitK.inv_offdiag {R : Type} [CommRing R] {n : ℕ} (t : GL (Fin n) R) (ht : ∀ i j, i ≠ j → t.1 i j = 0) :
    ∀ i j, i ≠ j → (t⁻¹).1 i j = 0 := by sorry
