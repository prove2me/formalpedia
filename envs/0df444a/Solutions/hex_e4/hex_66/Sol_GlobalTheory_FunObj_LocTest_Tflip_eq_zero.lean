-- Prove2me | solution 1 for GlobalTheory.FunObj.LocTest.Tflip_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:20:17.127244+00:00
-- url     : https://prove2.me/submissions/14b8bb33-856e-4877-8378-39e3a0a27789

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_e8.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MoveArgsOneTranspose
import Theorems.hex_56.hex_16.Thm_GlobalTheory_FunObj_LocTest_flips_eq_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTest
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.FunObj.LocTest
theorem _root_.solution {G : GridData L sc} (W : G.Weil) (B : Frames G) (t : T) (Φ : G.Datum) (w : Pl D.host.E) {n : ℕ}
    (hn : D.R.m = n + 1) (x : (locGrid G t w).Args) (hx : x (.theta (n + 1) n) ∉ matLat _ (stdLat (Kw w) _)) :
    Tflip W B t Φ w x = 0 := by
  have e : ∃ l, flipOrder D.R.m = l ++ [(n, n)] := by
    rw [hn, flipOrder, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, ← List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨l, e⟩ := e
  rw [Tflip, flipStage, e]
  exact flips_eq_zero _ _ _ _ _ _ _ _ hx
end GlobalTheory.FunObj.LocTest
