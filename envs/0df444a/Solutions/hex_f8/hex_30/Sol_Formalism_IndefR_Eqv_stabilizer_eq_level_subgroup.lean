-- Prove2me | solution 1 for Formalism.IndefR.Eqv.stabilizer_eq_level_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:24:54.729868+00:00
-- url     : https://prove2.me/submissions/3ef4a779-0a95-4752-bcfe-bdf163996aec

import Definitions.hex_af.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasBrg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open scoped TensorProduct Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : UI.Frames D V)
namespace Formalism.IndefR.Eqv
theorem _root_.solution : (UI.instV fr).Kset = {x : (UI.instV fr).Gf |
    (x : GL (Fin (UI.instV fr).n) ((UI.instV fr).E ⊗[(UI.instV fr).F] Formalism.MainNotions.S.Af (UI.instV fr).F)) ∈
      Formalism.UG.stabGL (lamAf (F := (UI.instV fr).F) (UI.instV fr).L) ∧
    ∀ y ∈ lamAf (F := (UI.instV fr).F) (UI.instV fr).L, ∃ z ∈ lamAf (F := (UI.instV fr).F) (UI.instV fr).L,
      ((x : GL (Fin (UI.instV fr).n) ((UI.instV fr).E ⊗[(UI.instV fr).F] Formalism.MainNotions.S.Af (UI.instV fr).F)) - 1 :
        Matrix (Fin (UI.instV fr).n) (Fin (UI.instV fr).n) ((UI.instV fr).E ⊗[(UI.instV fr).F] Formalism.MainNotions.S.Af (UI.instV fr).F)) *ᵥ y =
        ((1 : ℕ) : (UI.instV fr).E ⊗[(UI.instV fr).F] Formalism.MainNotions.S.Af (UI.instV fr).F) • z} := by
  ext x
  constructor
  · intro hx
    refine ⟨hx, fun y hy => ⟨_, Submodule.sub_mem _ ((hx y).mp hy) hy, ?_⟩⟩
    rw [Nat.cast_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
  · intro hx
    exact hx.1
end Formalism.IndefR.Eqv
