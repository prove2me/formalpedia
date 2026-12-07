-- Prove2me | solution 1 for GlobalTheory.Twist.LastStepExists.exists_lastStep_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:32:13.926505+00:00
-- url     : https://prove2.me/submissions/e9f98000-b351-4d0d-88ea-cbcb1808581c

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_c4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLastStepRealIntertwinerStatement
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepIntertwinerChain
import Theorems.hex_35.hex_58.Thm_GlobalTheory_T_definite_lastStep_real_intertwiner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Twist GlobalTheory.Twist.LastStepExists
namespace GlobalTheory.Twist.LastStepExists
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → R.IsChainW → R.ex_ItX := by
  intro D G _ _ Pl0 T A Ks _ _ _ R hLev hFam hMod hW
  obtain ⟨-, It, hIt⟩ := GlobalTheory.T.definite_lastStep_real_intertwiner D G Pl0 T A Ks R hLev hFam hMod hW.ωX hW.vX
  exact ⟨It, fun t => hIt t⟩
end GlobalTheory.Twist.LastStepExists
