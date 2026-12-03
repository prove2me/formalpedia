-- Prove2me | solution 1 for Formalism.L2.Col.hxPr_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:14:40.690633+00:00
-- url     : https://prove2.me/submissions/9cffa61e-0279-4708-8a27-1df5ef473349

import Definitions.hex_88.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedCH
import Definitions.hex_7d.hex_65.Def_Formalism_LocalToGlobal_Columns_TiedCB
import Definitions.hex_a7.hex_39.Def_Formalism_LocalToGlobal_Columns_HxMemMap
import Theorems.hex_4a.hex_86.Thm_Formalism_L2_Col_hxPr_eq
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec}
variable (u : D.what₂.Word)
variable {u} (A : CF.AtTTied u) (P : ∀ i hi, CF.LvTied u A i hi)
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) :
    Function.Surjective (hxPr A P i v c) := by
  intro q
  obtain ⟨z, rfl⟩ := (P i hi).pr_surj v c q
  refine ⟨⟨(CF.crdN D i hi).symm z.1, (hx_mem_Ld u i hi c _).1 (by rw [LinearEquiv.apply_symm_apply]; exact z.2)⟩, ?_⟩
  rw [hxPr_eq A P i hi]
  congr 1
  exact Subtype.ext ((CF.crdN D i hi).apply_symm_apply z.1)
end Formalism.L2.Col
