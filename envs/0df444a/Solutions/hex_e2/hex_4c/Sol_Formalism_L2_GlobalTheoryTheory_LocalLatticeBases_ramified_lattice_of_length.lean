-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_of_length
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:00.281701+00:00
-- url     : https://prove2.me/submissions/476a7027-c955-48d7-976d-4e1874b306b8

import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_MetricDisjointSupportOrthogonal
import Definitions.hex_dd.hex_00.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PolynomialFunctionFrameTranslate
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_59.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeFormulaOfCharacterFinite
import Theorems.hex_36.hex_76.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_free_rank_model_of_split
import Theorems.hex_00.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_lattice_of_free_model
import Theorems.hex_d2.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rank_level_zero_pos
import Theorems.hex_ca.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slope_formula_of_character_finite
import Theorems.hex_34.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_splitAtT_of_tied
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}
theorem ramified_lattice_of_slope_and_length (hs : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf → SplitAtT Tf.atT)
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u → Formalism.MainNotions.product_first_zeroth_parts.admS D u →
      RamifiedSlopeFormula D u ∧ LatticeInclusionLength D u) : RamifiedLatticeFamily :=
  ramified_lattice_of_free_model fun D u hF hS hA => by
    obtain ⟨Tf, hC⟩ := hF
    exact ⟨free_rank_model_of_split Tf hA (hs D u Tf hC), rank_level_zero_pos Tf hA, h D u ⟨Tf, hC⟩ hS hA⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end
end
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
theorem solution
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u → Formalism.MainNotions.product_first_zeroth_parts.admS D u → LatticeInclusionLength D u) :
    RamifiedLatticeFamily := by
  exact ramified_lattice_of_slope_and_length (fun _ _ Tf _ => splitAtT_of_tied Tf.atT) fun D u hF hS hA => by
    have hL := h D u hF hS hA
    obtain ⟨Tf, hC⟩ := hF
    exact ⟨slope_formula_of_character_finite hS Tf hC hA, hL⟩
