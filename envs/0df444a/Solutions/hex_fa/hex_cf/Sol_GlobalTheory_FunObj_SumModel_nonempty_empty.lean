-- Prove2me | solution 1 for GlobalTheory.FunObj.SumModel.nonempty_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:20:20.282325+00:00
-- url     : https://prove2.me/submissions/e77306e2-d531-4180-9323-97b25d74fa4c

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FrameSignSimple
import Theorems.hex_be.hex_c5.Thm_GlobalTheory_FunObj_SumModel_exists_places
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_AdelicFrame_exists_isFrame
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SumModel
open GlobalTheory.ChiGrid Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.FunObj.SumModel
theorem _root_.solution {G : GridData L sc} (W : G.Weil) (N : Std G (∅ : Set T)) (Z : Normal W N) : Nonempty (GridChoice W ∅) := by
  obtain ⟨PA, h1, h2⟩ := exists_places (D := D)
  have h : ∀ j, ∃ β : GL (Fin (G.V (.top j)).rank) (Lev.EAf D), j ≤ D.R.m → IsFrame β (G.Λ (.top j)) := fun j => by
    by_cases hj : j ≤ D.R.m
    · have hl := (G.isV (X := .top j) hj fun _ e => by cases e).sd.1
      obtain ⟨β, hβ⟩ := GlobalTheory.AdelicFrame.exists_isFrame D.host.F _ hl.fg hl.span_eq_top
      exact ⟨β, fun _ => hβ⟩
    · exact ⟨1, fun a => absurd a hj⟩
  choose β hβ using h
  exact ⟨⟨Classical.arbitrary _, β, hβ, fun _ h => h.elim, fun _ h => h.elim, N, Z, PA, h1, h2⟩⟩
end GlobalTheory.FunObj.SumModel
