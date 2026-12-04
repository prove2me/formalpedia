-- Prove2me | solution 1 for GlobalTheory.MetricTest.exists_isMetricAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:00.873134+00:00
-- url     : https://prove2.me/submissions/23d304e6-3a06-47be-9d77-19c996c301f0

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataNonemptyField
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TangentVectorExistsUniqueUniformisingVector
import Definitions.hex_c1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaSectionNormAndHermitianFormIndepUniformisat
import Definitions.hex_c7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsFramePolynomialOfRuleNumberField
import Definitions.hex_b1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FramePolynomialEquivariantAndNeZero
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieBasisIffTangentBasisPullbackUniversal
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_da.hex_e3.Def_Development_AbelianVarietyTheory_Counterexamples_MetricPositivity_PosSemidefOfIsMetric
import Theorems.hex_11.hex_da.Thm_GlobalTheory_Frames_lieBasis_iff_tanBasis
import Theorems.hex_fa.hex_07.Thm_GlobalTheory_Frames_secNZ_of_secGen
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_3b.hex_a8.Thm_GlobalTheory_KeyPow_exists_isAddFundamentalDomain
import Theorems.hex_ee.hex_07.Thm_GlobalTheory_KeyPow_exists_isFn
import Theorems.hex_b7.hex_64.Thm_GlobalTheory_LamT_nonempty_fibKey
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_e9.hex_1c.Thm_GlobalTheory_SecTieEx_secTie_exists_unique
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_de.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_push


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.MetricTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.MetricTest
theorem _root_.solution (hpq : 1 ≤ Dw.p + Dw.q) (x : Sp ℂ ⟶ Xo.X) (s : LB.Sec (PPx x))
    (uu : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber ℂ) ⟶ Xo.univ.t.G.left))
    (hgen : SecGen x s) (ht : ∀ τ i, IsTanAt x (uu τ i)) : ∃ N Gr, IsMetricAt x s uu N Gr := by
  obtain ⟨Φ₀⟩ := GlobalTheory.LamT.nonempty_fibKey E H Dw l Xo ℂ x hpq
  obtain ⟨-, hex, huniq⟩ := GlobalTheory.SecTieEx.secTie_exists_unique E H Dw l Xo ℂ x Φ₀.T.t Φ₀.m
  obtain ⟨th, hth⟩ := hex s
  have hnz := (huniq th s hth).2.1
    (GlobalTheory.Frames.secNZ_of_secGen GlobalTheory.lawsFieldsSeparately.2.1 E H Dw l Xo ℂ x s hgen)
  let Φ : FibKey Xo ℂ x := { Φ₀ with th := th, th_ne := hnz }
  obtain ⟨u, Hm, χ, -, hAH, hr, hd, -⟩ := GlobalTheory.thetaUnifAV_all Φ.key.P Φ.key.rig Φ.key.rig_gen
  obtain ⟨θ, hθ⟩ := KeyPow.exists_isFn Φ.key.P.isLB u Φ.key.th
  obtain ⟨Fd, hF⟩ := KeyPow.exists_isAddFundamentalDomain u
  have lift := (GlobalTheory.Frames.lieBasis_iff_tanBasis E H Dw l Xo ℂ x Φ.T.t.G Φ.m.φ Φ.m.cart).1
  choose w hw using fun b i => lift (uu b i) (ht b i)
  have htan : ∀ b i, IsTangent (w b i) := fun b i =>
    (Chart.tan_push Φ.m.cart (w b i)).2 (by rw [hw b i]; exact (ht b i).2)
  choose W hW using fun b i => (hd (w b i) (htan b i)).exists
  exact ⟨_, fun b i k => Real.pi * hermForm Hm (W b k) (W b i), Φ, u, Hm, χ, θ, Fd, w, W, hth, hAH, hr, hθ, hF, rfl,
    fun b i => ⟨hw b i, hW b i⟩, fun _ _ _ => rfl⟩
end GlobalTheory.MetricTest
