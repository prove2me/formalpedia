-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.germKill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:02:58.17815+00:00
-- url     : https://prove2.me/submissions/39e617d2-3d7a-40e9-80e6-646f546e5af0

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
import Theorems.hex_5d.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Kill_inj2
import Theorems.hex_2d.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Kill_linc
import Theorems.hex_2f.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Kill_dz
import Theorems.hex_1a.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Kill_inv
import Theorems.hex_cd.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Kill_identity
import Theorems.hex_e6.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Kill_additive
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_fe.hex_bd.Thm_GlobalTheory_T_multiplication_by_p_factors_frobenius
import Theorems.hex_09.hex_58.Thm_GlobalTheory_T_pow_one_series_p_formula
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Kill
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.DerivEndo
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.CompanionTheory.Ar.Kill
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : Germ.FB R d O) (u : Fin d → R) (g : Germ.PS R 2 d), alpha B p u = 0 → pow1 B p = Germ.ev (n := 2) ![ptPow R d p 0, Germ.pt R d 1] g → ∀ j, MvPowerSeries.pderiv R ((0 : Fin 1), j) (∑ i, MvPowerSeries.C (u i) * Germ.ev (n := 1) ![0, Germ.pt R d 0] (MvPowerSeries.pderiv R ((0 : Fin 2), i) g)) = 0 := by
  intro R _ p _ _ d O _ _ B u g hal hg j
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [alpha_apply] at hal
  have h1 : (hw B p).mulVec u = 0 := congrArg Prod.fst hal
  have h2 : (am B p).transpose.mulVec u = 0 := congrArg Prod.snd hal
  obtain ⟨V, hV0, hVact, hVlin⟩ := GlobalTheory.T.multiplication_by_p_factors_frobenius R p d O B
  obtain ⟨g₀, hax, hg₀, hbil⟩ := GlobalTheory.T.pow_one_series_p_formula R p d O B
  obtain rfl : g = g₀ := inj2 hp (hg.symm.trans hg₀)
  have hid := identity B V g hV0 hVact hg
  have hadd := additive hp B.G.F B.G.const u g B.ph2 (MvPowerSeries.map (frobenius R p) B.ph2) V hV0
    (by rw [hVlin]; exact h1) hax.1 B.cocycleRight_zero_fst hid
  have hz := dz B.G _ _ hp hadd
  refine inv B.G (fun k => pderiv R ((0 : Fin 1), k)
    (∑ i, C (u i) * ev (n := 1) ![0, pt R d 0] (pderiv R ((0 : Fin 2), i) g))) (fun j' => ?_) j
  rw [hz j', linc, hbil, h2]
  simp
end GlobalTheory.CompanionTheory.Ar.Kill
