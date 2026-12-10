-- Prove2me | solution 1 for Formalism.L2.Col.stepBwTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:32.159487+00:00
-- url     : https://prove2.me/submissions/a965f5e5-57d5-41b3-99dd-f3fddacf851e

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Definitions.hex_c1.hex_01.Def_Formalism_LocalToGlobal_Columns_TiedValBw
import Definitions.hex_77.hex_a0.Def_Formalism_LocalToGlobal_Columns_TiedValBwP
import Definitions.hex_27.hex_30.Def_Formalism_LocalToGlobal_Columns_TiedValAll
import Theorems.hex_b5.hex_ab.Thm_Formalism_L2_Col_Val_bw
import Theorems.hex_e7.hex_53.Thm_Formalism_L2_Col_bwTie_of
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ)
  (hi : i ≤ d.R.m)
namespace Formalism.L2.Col
theorem _root_.solution : CF.BwTie (atTTied a hH u) (valuationAgreementConcrete a hS hH hP u i hi) :=
  bwTie_of a hS hH hP u i hi (valuationAgreementConcrete a hS hH hP u i hi) rfl
    (Val.bw (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ d.star_cx u i d.what₂.places d.plEq hH.val_eq (valCrd a hS hH u i hi)
      (atTTied a hH u).Pv (fun _ => Ideal.mk_ker))
end Formalism.L2.Col
