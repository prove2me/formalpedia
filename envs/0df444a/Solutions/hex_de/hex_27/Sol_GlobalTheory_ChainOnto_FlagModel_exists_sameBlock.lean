-- Prove2me | solution 1 for GlobalTheory.ChainOnto.FlagModel.exists_sameBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:18:49.197147+00:00
-- url     : https://prove2.me/submissions/ca766bd1-54c3-4b35-abe9-d0500d13bf7a

import Mathlib
import Definitions.hex_4f.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
import Definitions.hex_89.hex_70.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevelLawOfPairLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.FlagModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {c : Com D} {s s' : PiLocalization₂ D}
namespace GlobalTheory.ChainOnto.FlagModel
theorem _root_.solution {j j' : ℕ} (hs : s.Is c j) (hs' : s'.Is c j') (hl : Lev.LiftsExist s'.V s'.β s'.L)
    (κ : GA D s.V) : ∃ κ', s'.InFlag κ' ∧ SameBlock s s' κ κ' := by
  obtain ⟨hr, ξ, hL⟩ := hs.lev
  obtain ⟨hr', ξ', hL'⟩ := hs'.lev
  have e : G0 s.L.Pg s.L.r = G0 s'.L.Pg s'.L.r := by rw [hL, hL']; rfl
  obtain ⟨κ', h1, h2, h3⟩ := hl (cast e (rTup s.β s.L (Lev.finE s.V κ)))
  refine ⟨κ', ⟨h1, h2⟩, ?_⟩
  unfold SameBlock
  rw [h3]
  exact (cast_heq _ _).symm
end GlobalTheory.ChainOnto.FlagModel
