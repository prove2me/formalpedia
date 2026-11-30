-- Prove2me | solution 1 for IxMeans.MeansTie.sixth_bound_iff_defined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:36:44.665011+00:00
-- url     : https://prove2.me/submissions/e1434c2c-c854-470a-a46a-7c7bcdd3f67d

import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
noncomputable section
open Finset
open IxMeans IxMeans.MeansTie
variable {Tau ι : Type} [Fintype Tau] [Fintype ι]
namespace IxMeans.MeansTie
theorem _root_.solution {P : MeansPack Tau ι} {Lv : Leaves Tau} (t : DefTie P Lv) :
    P.I6 ↔ ∑ q ∈ P.e.support, Lv.eDef P q * Real.log q ≤ Ce * P.LL0 * P.U1 + Lv.PPeDef P + XWDef P := by
  unfold MeansPack.I6
  simp only [t.he, t.hPPe, t.hXW]
end IxMeans.MeansTie
