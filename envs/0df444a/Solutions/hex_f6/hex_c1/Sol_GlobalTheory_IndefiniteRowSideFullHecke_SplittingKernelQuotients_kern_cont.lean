-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.kern_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:27.897527+00:00
-- url     : https://prove2.me/submissions/0e42428a-b8b1-44c7-baf0-e5908e2f0804

import Mathlib
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms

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
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {χA χB : (AE D)ˣ →* Circle} {om : Rep ψ A B}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients
theorem _root_.solution (hw : IsWeil ψ χA χB om) (f : Theta ψ A B) : Continuous fun p : GA D A × GA D B => kern om f p.1 p.2 :=
  hw.cont f 0
end GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients
