-- Prove2me | solution 1 for GlobalTheory.SplitPrimeData.value_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:07.667595+00:00
-- url     : https://prove2.me/submissions/891f2335-85ea-429b-bf6c-0d6210aad97e

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_b5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelMulSplit
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEquivariantFunOnSpanningFamilies
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_d1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentWeight
import Definitions.hex_14.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatLargeCoeff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.SplitPrimeData
namespace GlobalTheory.SplitPrimeData
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    {l : Level H} (Xo : Moduli Dw l) (c : Coeff l) {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (hm : ζ ∈ c.F) (f : Rul Xo c) (hf : f ^ N = 1) (y : FrPt Xo c (CAt c.F.val.toRingHom))
    (h0 : evR Xo c f y ≠ 0) : ∃ a : c.F, evR Xo c f y = algebraMap c.F (CAt c.F.val.toRingHom) a := by
  have : IsDomain (CAt c.F.val.toRingHom) := inferInstanceAs (IsDomain ℂ)
  have hmul : ∀ a b : Rul Xo c, evR Xo c (a * b) y = evR Xo c a y * evR Xo c b y :=
    fun a b => evalAt_mul _ _ a b y
  have e₁ : evR Xo c 1 y = 1 := by
    have := hmul f 1
    rw [mul_one] at this
    exact (mul_eq_left₀ h0).1 this.symm
  have e₂ : ∀ m : ℕ, evR Xo c (f ^ m) y = evR Xo c f y ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, e₁]
    | succ m ih => rw [pow_succ, pow_succ, hmul, ih]
  have e₃ := e₂ N
  rw [hf, e₁] at e₃
  have : NeZero N := ⟨hN.ne'⟩
  let z : ℂ := evR Xo c f (S := CAt c.F.val.toRingHom) y
  have e₄ : z ^ N = 1 := e₃.symm
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one e₄
  exact ⟨⟨ζ ^ i, pow_mem hm i⟩, hi.symm⟩
end GlobalTheory.SplitPrimeData
