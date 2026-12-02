-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.RealProp.exists_geoFun_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:26:08.060707+00:00
-- url     : https://prove2.me/submissions/ccb50c2a-73ad-452f-bbb2-341acf243416

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_3a.hex_79.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PolarizationPolynomialCoeffBoundStatement
import Definitions.hex_74.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeLinearFunctionalsStatement
import Definitions.hex_67.hex_38.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreementStatement
import Definitions.hex_ed.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerProportional
import Theorems.hex_c2.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_eval_toWt
import Theorems.hex_c8.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_eval_degPoly_comap_some
import Theorems.hex_28.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_exists_flagDeg_eq
import Theorems.hex_74.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_RealTie_n_pos
import Theorems.hex_c5.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_dimFl_eq_antisymDegree
import Theorems.hex_68.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_toA_linRoot_pow
import Theorems.hex_c3.hex_c0.Thm_GlobalTheory_T_real_tower_geometric_agreement
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory.CompanionTheory.Ar.Top.RealProp
namespace GlobalTheory.CompanionTheory.Ar.Top.RealProp
theorem _root_.solution (hProp : PB.Proportional) (hI : PB.Inputs) (II : IntersectionSystem)
    (hII : IsFullIntersectionSystem II) {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} [Nonempty Ψ]
    {T : RootTower Ψ N} (R : RealTower T) (hU : R.Unif) (c : T.Comp) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (B : ℕ) (lam : Wt Ψ N),
      (T.M B c).geoFun (toA (linRoot lam ^ dimFl Ψ N)) = κ * flagDeg lam := by
  have hN2 : 2 ≤ N := by have := T.j_pos; have := T.j_lt; omega
  obtain ⟨⟨c0, hc0, hdeg⟩, hall⟩ := hProp hI Ψ N T.j hN2 T.j_lt.le
  obtain ⟨hvol, htoWt⟩ := hall (dimFl Ψ N) ((R.Sys c).comap some) (dimFl_eq_antisymDegree Ψ N) (hU c)
  obtain ⟨cf, hcf, hflag⟩ := exists_flagDeg_eq Ψ N
  have hnR : (0 : ℝ) < (R.n c : ℝ) := by exact_mod_cast RealTie_n_pos (R.tie 0 c)
  refine ⟨PB.volOf ((R.Sys c).comap some) * c0 / ((R.n c : ℝ) * cf),
    div_pos (mul_pos hvol hc0) (mul_pos hnR hcf), fun B lam => ?_⟩
  have key := GlobalTheory.T.real_tower_geometric_agreement hI II hII Ψ N (T.M B c) (R.Sys c) (R.n c) (R.tie B c) lam 0
  rw [zero_div, ← toA_linRoot_pow] at key
  have e1 : eval (PB.gapS (fun x : Ψ × Fin N => lam x.1 x.2) 0) (R.Sys c).degPoly
      = PB.volOf ((R.Sys c).comap some) * c0 * eval (fun x : Ψ × Fin N => lam x.1 x.2) (antisymDelta Ψ N) := by
    show eval (fun o : Option (Ψ × Fin N) => o.elim 0 (PB.gap fun x : Ψ × Fin N => lam x.1 x.2)) (R.Sys c).degPoly = _
    rw [← eval_degPoly_comap_some (R.Sys c) (PB.gap fun x : Ψ × Fin N => lam x.1 x.2),
      ← eval_toWt (fun x : Ψ × Fin N => lam x.1 x.2), htoWt, hdeg]
    simp only [map_mul, eval_C]
    ring
  have key2 := key.trans e1
  rw [hflag lam, div_mul_eq_mul_div, eq_div_iff (mul_pos hnR hcf).ne']
  linear_combination cf * key2
end GlobalTheory.CompanionTheory.Ar.Top.RealProp
