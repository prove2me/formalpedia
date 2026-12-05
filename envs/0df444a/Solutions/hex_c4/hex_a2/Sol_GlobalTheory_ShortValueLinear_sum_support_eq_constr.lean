-- Prove2me | solution 1 for GlobalTheory.ShortValueLinear.sum_support_eq_constr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:38:31.449529+00:00
-- url     : https://prove2.me/submissions/4700d9d3-9234-406f-b4ee-4d65bb415d27

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_c2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueLinearInPolynomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.RunIn
open GlobalTheory GlobalTheory.ShortValueLinear
theorem solution {ι F S : Type} [Field F] [CommRing S] [Algebra F S]
    (G : (ι →₀ ℕ) → S) (P : MvPolynomial ι F) :
    ∑ m ∈ P.support, algebraMap F S (P.coeff m) * G m =
      (MvPolynomial.basisMonomials ι F).constr F G P := by
  classical
  rw [Module.Basis.constr_apply, Finsupp.sum]
  refine Finset.sum_congr ?_ fun μ _ => ?_
  · ext μ
    simp [MvPolynomial.basisMonomials]
    exact Iff.rfl
  · simp [MvPolynomial.basisMonomials, Algebra.smul_def]
    rfl
