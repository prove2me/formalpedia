-- Prove2me | solution 1 for Formalism.L2.Col.glk_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:05:34.796757+00:00
-- url     : https://prove2.me/submissions/8b5540d6-8deb-4722-b1a1-2d45c9199371

import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
import Theorems.hex_b9.hex_6d.Thm_Formalism_L2_Col_glk_prod_i

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM InJ)
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (hPr : Pr.Ok)
namespace Formalism.L2.Col
theorem _root_.solution (A : Pr.vGs → ℂ) :
    ∏ w : Pr.vGs, A w =
      ∏ i : Fin 2, ∏ᶠ (v : HeightOneSpectrum (𝓞 X.F)) (h : (Pr.g i : 𝓞 X.F) ∈ v.asIdeal), A (gwOf hc hPr i v h) := by
  classical
  have h0 : ∏ w : Pr.vGs, A w = ∏ w ∈ Pr.vGs, (if h : w ∈ Pr.vGs then A ⟨w, h⟩ else 1) := by
    rw [← Finset.prod_coe_sort Pr.vGs]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [dif_pos w.2]
  have hd : Disjoint (Pr.vG 0) (Pr.vG 1) := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    exact hPr.g_ne ((hPr.vG_norm 0 w h0).symm.trans (hPr.vG_norm 1 w h1))
  rw [h0, Fin.prod_univ_two, ← glk_prod_i hc hPr A 0, ← glk_prod_i hc hPr A 1]
  unfold Primes.vGs
  convert Finset.prod_union hd using 2
end Formalism.L2.Col
