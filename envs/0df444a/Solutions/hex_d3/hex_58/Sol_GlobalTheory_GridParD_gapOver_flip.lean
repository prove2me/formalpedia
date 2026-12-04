-- Prove2me | solution 1 for GlobalTheory.GridParD.gapOver_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:43.797977+00:00
-- url     : https://prove2.me/submissions/82eca21b-d2ee-45ac-a976-4d1bc818224f

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDataAtRealPlaceNegFirstLowEndLtCloud
import Theorems.hex_bf.hex_94.Thm_GlobalTheory_SignedHC_HeInterlace_flip
import Theorems.hex_01.hex_d5.Thm_GlobalTheory_SignedHC_mem_flip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.GridParD
open GlobalTheory.SignedHC Finset
namespace GlobalTheory.GridParD
theorem _root_.solution {S : SPar} {g : ℚ} (H : GapOver S g) : GapOver (flip S) g := by
  intro x hx y hy hs
  exact H (x.1, !x.2) (mem_flip.1 hx) (y.1, !y.2) (mem_flip.1 hy) fun e => hs (Bool.not_inj e)
end GlobalTheory.GridParD
