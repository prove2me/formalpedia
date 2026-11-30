-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.psd_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:24:57.001223+00:00
-- url     : https://prove2.me/submissions/0b16acce-9680-4020-b8a0-87bd67a4566c

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_3c.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCKer
import Theorems.hex_42.hex_35.Thm_Formalism_FourierDecayAlt_P_PBC_psd_diag
import Theorems.hex_66.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBC_psd_entry
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution {Z : Type} (P : Finset Z) (K : Z → Z → ℂ) (hK : TB.PSDOn P K) {p q : Z} (hp : p ∈ P)
    (hq : q ∈ P) (B : ℝ) (hBp : ‖K p p‖ ≤ B) (hBq : ‖K q q‖ ≤ B) : ‖K p q‖ ≤ B := by
  have h := psd_entry P K hK hp hq
  have hp' : (K p p).re ≤ B := (Complex.re_le_norm _).trans hBp
  have hq' : (K q q).re ≤ B := (Complex.re_le_norm _).trans hBq
  have hpd := (Complex.nonneg_iff.mp (psd_diag P K hK hp)).1
  have hqd := (Complex.nonneg_iff.mp (psd_diag P K hK hq)).1
  have hB : 0 ≤ B := (norm_nonneg _).trans hBp
  have h2 : ‖K p q‖ ^ 2 ≤ B ^ 2 := h.trans (by nlinarith)
  nlinarith [norm_nonneg (K p q)]
end Formalism.FourierDecayAlt.P.PBC
