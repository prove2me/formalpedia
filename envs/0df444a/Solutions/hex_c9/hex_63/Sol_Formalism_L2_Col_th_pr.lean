-- Prove2me | solution 1 for Formalism.L2.Col.th_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:13:01.247585+00:00
-- url     : https://prove2.me/submissions/7693324a-d0fe-40ef-83d4-78955c551cb8

import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec} {u : D.what₂.Word} (A : CF.AtTTied u) (P : ∀ i hi, CF.LvTied u A i hi)
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (z : ↥(CH.Ld D u i c)) (z' : ↥(CF.Ld D u i hi c))
    (h : z'.1 = CF.crdN D i hi z.1) : (P i hi).pr v c z' = hxPr A P i v c z := by
  rw [hxPr_eq A P i hi]
  congr 1
  exact Subtype.ext h
end Formalism.L2.Col
