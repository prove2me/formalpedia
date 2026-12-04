-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.WeightFlagWeyl.IsFrameExtremalUnit.extremal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:23.896476+00:00
-- url     : https://prove2.me/submissions/f5a0be9b-a53f-4b7d-a5ba-e522650f543d

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_c7.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeightFlagWeyl
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightFlagWeyl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.IndefiniteRowSideFullHecke.WeightFlagWeyl
namespace IsFrameExtremalUnit
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {w : H} (h : IsFrameExtremalUnit ε lam σ w) :
    IsExtremalUnit ε lam σ w :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ hs => ⟨hs.1.1, hs.2⟩⟩
end IsFrameExtremalUnit
end GlobalTheory.IndefiniteRowSideFullHecke.WeightFlagWeyl
