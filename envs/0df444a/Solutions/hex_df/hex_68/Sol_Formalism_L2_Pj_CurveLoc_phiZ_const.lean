-- Prove2me | solution 1 for Formalism.L2.Pj.CurveLoc.phiZ_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:26.104069+00:00
-- url     : https://prove2.me/submissions/18978a6b-967b-4b34-8d07-73f608d63f0d

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Theorems.hex_82.hex_6e.Thm_Formalism_L2_Pj_CurveLoc_psiZ_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {Ω : Type} [CommRing Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
namespace Formalism.L2.Pj.CurveLoc
theorem _root_.solution (c : B.KO) :
    phiZ X la N Ω gF w (constF X la N w c) = psiZ X la N w gF (algebraMap B.KO Ω c) := by
  rw [constF, RingHom.comp_apply, (phiZ X la N Ω gF w).commutes, psiZ_apply,
    IsScalarTower.algebraMap_apply (Kp X la N) (RZ X la N Ω) (RZs X la N Ω gF w)]
  congr 1
  show (algebraMap (X.Kl la) (Kp X la N) (algebraMap B.KO (X.Kl la) c)) ⊗ₜ[X.Kl la] (1 : X.Kl la ⊗[B.KO] Ω) = _
  rw [Algebra.algebraMap_eq_smul_one (algebraMap B.KO (X.Kl la) c), TensorProduct.smul_tmul,
    Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Algebra.algebraMap_eq_smul_one c, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
end Formalism.L2.Pj.CurveLoc
