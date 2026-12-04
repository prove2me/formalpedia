-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.PosH.sub_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:57:36.57154+00:00
-- url     : https://prove2.me/submissions/67c86d4e-4081-42d1-9564-3eb652a0373c

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_59.hex_57.Thm_Formalism_L2_Col_GFamS_PosH_sub_maj
import Theorems.hex_a9.hex_b3.Thm_Formalism_L2_Col_GFam_PosH_sub_maj
import Theorems.hex_64.hex_97.Thm_Formalism_L2_Col_GSD_PosH_sub_maj
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_normAt_eq_sqrt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
variable {F}
namespace Formalism.L2.Col.GFamS
namespace PosH
theorem _root_.solution {h : F.Ok} (hp : F.PosH h) (U : Submodule K F.Forms) (v : InfinitePlace K) (x : U) :
    normAt (F.subB h U) (restrFrame (F.subMat h U) (F.hGram h)) v x =
      normAt (F.hB h) (stdFrame (F.hGram h)) v (x : F.Forms) := by
  rw [normAt_eq_sqrt, normAt_eq_sqrt, hp.sub_maj]
end PosH
end Formalism.L2.Col.GFamS
