-- Prove2me | solution 1 for Formalism.L2.Pj.nonzero_divisor_cusp_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:46:46.010082+00:00
-- url     : https://prove2.me/submissions/c5721779-800d-41cf-a708-3d65e43884e8

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_cf.hex_69.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocalUnitReduction_IsUnitMkOfForallPrime
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Theorems.hex_7e.hex_26.Thm_Formalism_L2_Pj_curveUnit_isUnit_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_81.hex_43.Thm_Formalism_L2_Pj_phiZ_apply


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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {ι : Type} (Ω : ι → Type) [∀ Z, Field (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)]
  (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)
namespace Formalism.L2.Pj
theorem _root_.solution
    (hInj : ∀ f : ↥(Frac0 X la w), (∀ Z, phiZ X la N (Ω Z) (gF Z) w f = 0) → f = 0)
    (F : X.Forms) (hF : ∀ Z, gF Z F ≠ 0) (b : ↥(Frac0 X la w))
    (hb : (b : Lw X la w) * algebraMap (Rp X la N) (Lw X la w) (emb X la N F) = 0) : b = 0 := by
  refine hInj b fun Z => ?_
  rw [phiZ_apply]
  have h1 := congrArg (lwZ X la N (Ω Z) (gF Z) w) hb
  rw [map_mul, map_zero] at h1
  exact (curveUnit_isUnit_emb X la N w (Ω Z) (gF Z) F (hF Z)).mul_left_eq_zero.mp h1
end Formalism.L2.Pj
