-- Prove2me | solution 1 for Formalism.L2.Col.dnNatTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:20:50.816706+00:00
-- url     : https://prove2.me/submissions/2d5d90e7-f696-4476-9e76-b39d9d161afb

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_27.hex_30.Def_Formalism_LocalToGlobal_Columns_TiedValAll
import Definitions.hex_57.hex_61.Def_Formalism_LocalToGlobal_Columns_TiedUpDnRec
import Theorems.hex_81.hex_a0.Thm_Formalism_L2_Col_tud_dn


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
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ)
  (hi : i ≤ d.R.m)
set_option maxHeartbeats 1000000
namespace Formalism.L2.Col
theorem _root_.solution (W : CF.ValTied (D := d.colRec a) u (atTTied a hH u).eV i hi (classAgreement a hS hH hP u i hi))
    (hW : ∀ s, (W.eY s).1 = s.1) : CF.DnNatTie (levelAgreement a hS hH u i hi) (classAgreement a hS hH hP u i hi) W :=
  fun v c g hg => tud_dn (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ d.star_cx u i (colDia (X := d.X) (Pr := d.Pr) d.R u i) (hP u i)
    (stepCrd a hS hH u i hi) W.eY hW v c g hg
end Formalism.L2.Col
