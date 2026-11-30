-- Prove2me | solution 1 for Formalism.L2.Pj.CurveLoc.good_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:26:01.648636+00:00
-- url     : https://prove2.me/submissions/2670ae65-ef11-46cc-bbcb-552d24b27ba0

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Theorems.hex_35.hex_ea.Thm_Formalism_L2_Pj_CurveLoc_good_phi
import Theorems.hex_a2.hex_e5.Thm_Formalism_L2_Pj_CurveLoc_good_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open Formalism.L2.Pj.CurveLoc
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
namespace Formalism.L2.Pj.CurveLoc
theorem _root_.solution (c : Kp X la N) {r : RZs X la N Ω gF w} (hr : Good X la N w gF r) : Good X la N w gF (c • r) := by
  rw [Algebra.smul_def, ← (phiZ X la N Ω gF w).commutes c]
  exact good_mul X la N w gF (good_phi X la N w gF _) hr
end Formalism.L2.Pj.CurveLoc
