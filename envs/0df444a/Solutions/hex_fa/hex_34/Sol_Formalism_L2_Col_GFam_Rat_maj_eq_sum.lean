-- Prove2me | solution 1 for Formalism.L2.Col.GFam.Rat.maj_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:23:55.309944+00:00
-- url     : https://prove2.me/submissions/4a8dd2ec-ea7f-487c-9039-ed1ee5980d71

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Theorems.hex_15.hex_e8.Thm_Formalism_L2_Col_GSD_Rat_maj_eq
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
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFam K)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}
namespace Formalism.L2.Col.GFam
namespace Rat
theorem _root_.solution (R : F.Rat) (h : F.Ok) (v : InfinitePlace K) (φ ψ : F.Forms) :
    majAt (F.hB h) (stdFrame (F.hGram h)) v φ ψ =
      ∑ b, majAt ((F.mem b).hB (h b)) (stdFrame ((F.mem b).hGram (h b))) v (φ b) (ψ b) := by
  rw [R.maj_eq h, F.ipAt_eq_sum]
  exact Finset.sum_congr rfl fun b _ => ((R.mem b).maj_eq (h b) v (φ b) (ψ b)).symm
end Rat
end Formalism.L2.Col.GFam
