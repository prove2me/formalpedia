-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.psd_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:53:57.262141+00:00
-- url     : https://prove2.me/submissions/51787772-aa86-4bc3-aacf-ee8875a651a1

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution {α : Type} (F : Finset α) (k1 k2 : α → α → ℂ) (h : ∀ x ∈ F, ∀ y ∈ F, k1 x y = k2 x y)
    (hk : TB.PSDOn F k1) : TB.PSDOn F k2 := by
  unfold TB.PSDOn at hk ⊢
  convert hk using 1
  ext x y
  exact (h x.1 x.2 y.1 y.2).symm
end Formalism.FourierDecayAlt.P.PBB
