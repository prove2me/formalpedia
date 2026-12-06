-- Prove2me | solution 2 for GlobalTheory.MinorWeight.Filt.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:44:59.495834+00:00
-- url     : https://prove2.me/submissions/bc473915-3629-48a8-8423-954ce6f908f7

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Theorems.hex_82.hex_d0.Thm_GlobalTheory_MinorWeight_wt_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
namespace GlobalTheory.MinorWeight
namespace Filt
theorem _root_.solution {τ : D.what₂.Tau} {N M : ℕ} {P Q : MvPolynomial (FVar D m n) ℂ} (h : Filt τ N P) (h' : Filt τ M Q) :
    Filt τ (N + M) (P * Q) := by
  classical
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q hs)
  rw [wt_add]
  exact Nat.add_le_add (h a ha) (h' b hb)
end Filt
end GlobalTheory.MinorWeight
