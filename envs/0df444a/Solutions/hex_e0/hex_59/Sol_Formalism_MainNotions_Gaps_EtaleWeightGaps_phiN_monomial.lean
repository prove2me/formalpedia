-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.phiN_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:13:25.383047+00:00
-- url     : https://prove2.me/submissions/cc7efba1-5ab7-4cf3-9d0b-b6361632e3b3

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open MvPolynomial
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
  (wF : WeightFamilies.Wt D j) (T : ℕ)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (θ : B.Cusp j wF) (m : Fin (WeightFamilies.dimY D j) →₀ ℕ) (c : Kp X la N) :
    phiN X la w wF T θ (monomial m c) = c • gN X la w wF T θ m := by
  have e : monomial m c = c • basisMonomials (Fin (WeightFamilies.dimY D j)) (Kp X la N) m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  unfold phiN
  rw [e, map_smul, Module.Basis.constr_basis]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
