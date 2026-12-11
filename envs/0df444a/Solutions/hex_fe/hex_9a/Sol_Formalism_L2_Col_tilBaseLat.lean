-- Prove2me | solution 1 for Formalism.L2.Col.tilBaseLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:00:01.983745+00:00
-- url     : https://prove2.me/submissions/616de06c-f8cd-42b9-a587-9eda1a55872c

import Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
import Definitions.hex_19.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedXpX
import Theorems.hex_12.hex_2d.Thm_Formalism_L2_Col_xp_baseLb
import Theorems.hex_48.hex_22.Thm_Formalism_L2_Col_xp_clsG_Lb
import Theorems.hex_fe.hex_94.Thm_Formalism_L2_Col_xp_clsPG_Lb
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_dd.hex_2b.Thm_Formalism_L2_Col_iXc_eq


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
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)
namespace Formalism.L2.Col
theorem _root_.solution (u : d.what₂.Word) : CF.TilBaseLat (tildeLatticeAgreement a hS hH hP u) (classAgreement a hS hH hQ u d.R.m le_rfl) := by
  have h1 := xp_clsG_Lb d.sp.cm d.hX d.hPr d.σ₀ u (d.lev d.R.m) (colDia (X := d.X) (Pr := d.Pr) d.R u d.R.m) (d.repr u d.R.m)
    (hQ u d.R.m) (fun c => (stepGSD (Pr := d.Pr) d.W d.lev u d.R.m).outSec.spec c) (stepCrd a hS hH u d.R.m le_rfl)
  have h2 := xp_clsPG_Lb d.sp.cm d.σ₀ d.levP.inv d.reprP hP (fun c => (ptGSD (Pr := d.Pr) d.W d.levP).outSec.spec c)
    (crdPr a hS hH)
  have h3 := xp_baseLb (E := d.X.E) (N_m_succ d.R) (basePi_of_ok (Pr := d.Pr) d.hX d.hPr u)
  have h4 := iXc_eq a hS
  refine h1.trans (h3.trans ?_)
  refine congrArg (fun t => t ⊔ Submodule.span (𝓞 d.host.E) {d.z0 u}) ?_
  rw [← h2, ← h4]
  rfl
end Formalism.L2.Col
