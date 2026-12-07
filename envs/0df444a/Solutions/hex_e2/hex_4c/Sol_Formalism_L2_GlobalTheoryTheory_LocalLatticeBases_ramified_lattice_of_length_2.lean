-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_of_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:07:29.408122+00:00
-- url     : https://prove2.me/submissions/675272d9-68ba-4778-9cd6-d634b18c4c23

import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_MetricDisjointSupportOrthogonal
import Definitions.hex_dd.hex_00.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PolynomialFunctionFrameTranslate
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_59.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeFormulaOfCharacterFinite
import Theorems.hex_ca.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slope_formula_of_character_finite
import Theorems.hex_7e.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_lattice_of_slope_and_length
import Theorems.hex_34.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_splitAtT_of_tied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u → Formalism.MainNotions.product_first_zeroth_parts.admS D u → LatticeInclusionLength D u) :
    RamifiedLatticeFamily :=
  ramified_lattice_of_slope_and_length (fun _ _ Tf _ => splitAtT_of_tied Tf.atT) fun D u hF hS hA => by
    have hL := h D u hF hS hA
    obtain ⟨Tf, hC⟩ := hF
    exact ⟨slope_formula_of_character_finite hS Tf hC hA, hL⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
