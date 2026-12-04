-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwG_change_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:17:45.025855+00:00
-- url     : https://prove2.me/submissions/18653635-1d46-48e5-99ba-eb73c147c105

import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Theorems.hex_4c.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_col_loc
import Theorems.hex_5d.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_locBasis_int
import Theorems.hex_c8.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_mulVec_col
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Classical
open scoped Matrix
variable (D : D7)
variable (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (w : D.what₂.places.Pl) (hw : OverT D u w) (τ : D.what₂.Tau) {n : ℕ}
    {L : Set (Fin n → D.host.E)} {B B₂ : GL (Fin n) D.host.E}
    (hB : IsLocBasis (D.mem u).A.T L B) (hB₂ : IsLocBasis (D.mem u).A.T L B₂) (a b : Fin n) :
    atInf (embT D) ((B₂⁻¹ * B : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) τ a b ∈ bwA_Ow D w := by
  obtain ⟨s, hs, hx⟩ := bwE_col_loc D u w hw hB b
  have h := bwE_locBasis_int D u w hw τ hB₂ _ s hs hx a
  rw [bwE_mulVec_col, ← Units.val_mul] at h
  exact h
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
