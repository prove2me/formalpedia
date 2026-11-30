-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.eMu0_symm_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:22:14.004223+00:00
-- url     : https://prove2.me/submissions/b850f906-4dde-458b-9c63-db11ba1c35be

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.BasicNotions.DV
variable {D : D7}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (T : TwForms D) (u : D.what₂.Word) (j : ℕ) (hj : j ≤ D.R.m) (w : D.what₂.places.Pl) :
    ∀ y ∈ (T.fm u D.what₂.mu0).S j w, (T.eMu0 u j hj).symm y ∈ (D.fm u).S j w := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span ?_
    exact (T.eMu0_lat u j hj _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Subring.smul_def, map_smul, ← Subring.smul_def]
    exact Submodule.smul_mem _ r hx
end Formalism.MainNotions.product_first_zeroth_parts
