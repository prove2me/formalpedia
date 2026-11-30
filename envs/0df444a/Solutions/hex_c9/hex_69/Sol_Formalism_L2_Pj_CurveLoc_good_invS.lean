-- Prove2me | solution 1 for Formalism.L2.Pj.CurveLoc.good_invS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:22:53.235232+00:00
-- url     : https://prove2.me/submissions/f66855eb-4cb6-4bf5-88a6-a002aa034752

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Theorems.hex_06.hex_4d.Thm_Formalism_L2_Pj_CurveLoc_phiZ_fraction_base
import Theorems.hex_35.hex_ea.Thm_Formalism_L2_Pj_CurveLoc_good_phi
import Theorems.hex_a2.hex_e5.Thm_Formalism_L2_Pj_CurveLoc_good_mul
import Theorems.hex_6c.hex_ee.Thm_Formalism_L2_Pj_CurveLoc_good_psi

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
theorem _root_.solution (hB : BirAt X N w gF) (hC : CountQAt X la N w gF) (k0 : Fin N)
    (hk0 : gF (X.inc wL (w k0)) ≠ 0) : Good X la N w gF (invS X la N w gF) := by
  have h1 : emb X la N (X.inc wL (w k0)) ∈ Vw X la N (addL (wt0 D j) wL 1) := by
    rw [add_zero_weight_one_eq]; exact emb_mem_Vw X la N wL (w k0)
  have e : invS X la N w gF =
      phiZ X la N Ω gF w (fr0 X la N w 1 _ h1) * psiZ X la N w gF (gF (X.inc wL (w k0)))⁻¹ := by
    rw [phiZ_fraction_base, pow_one, mul_right_comm, ← map_mul, mul_inv_cancel₀ hk0, map_one, one_mul]
  rw [e]
  exact good_mul X la N w gF (good_phi X la N w gF _) (good_psi X la N w gF hB hC _)
end Formalism.L2.Pj.CurveLoc
