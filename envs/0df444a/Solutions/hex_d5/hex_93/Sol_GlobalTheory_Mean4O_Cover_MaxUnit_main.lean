-- Prove2me | solution 1 for GlobalTheory.Mean4O.Cover.MaxUnit.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:49.143104+00:00
-- url     : https://prove2.me/submissions/dbbae34f-2b62-4fac-b699-3302a41e9103

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_00.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicPointSpecializing
import Definitions.hex_53.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBound
import Definitions.hex_39.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionRegularFunctionsGoodPrimes
import Theorems.hex_3e.hex_05.Thm_GlobalTheory_Mean4O_Cover_MaxUnit_unitAt_of_w_valAt_eq_one
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_30.hex_96.Thm_GlobalTheory_Mean4O_Cover_RegOverP_isUnit_natCast_stalk_iff
import Theorems.hex_41.hex_95.Thm_GlobalTheory_Mean4O_Cover_RegOverP_regAt_of_values_over
import Theorems.hex_e4.hex_44.Thm_GlobalTheory_Mean4O_Cover_ThroughFibre_exists_algPt_through
import Theorems.hex_3b.hex_79.Thm_GlobalTheory_NormExt_unitAt_of_specializes
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.WholeFlag GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cover GlobalTheory.Mean4O.Cover.MaxUnit
namespace GlobalTheory.Mean4O.Cover.MaxUnit
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (p : ℕ), p.Prime → ∀ (W : Y.X.Opens), genericPoint Y.X ∈ W → ∀ (U : V.X.Opens) {S : Type} (f : S → V.X.functionField), (∀ s (z : V.G), V.j z ∈ U → RegAt (V.j z) (f s)) → (∀ v : HeightOneSpectrum (𝓞 F), resP v = p → ∀ (e : TrueGeo.Ext v) (y : AlgPt Y), below y.1 ∈ W → ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j → ⊤ ≤ yt ⁻¹ᵁ U → (∀ s, e.w (valAt (z ≫ V.j) (f s)) ≤ 1) ∧ ∃ s, e.w (valAt (z ≫ V.j) (f s)) = 1) → ∀ x ∈ U, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ s, UnitAt x (f s) := by
  intro F _ _ Y V p hp W hW U S f hgen hval x hxU hx
  obtain ⟨v, e, y, z, yt, hres, hyW, hzy, hc, hU, hsp⟩ :=
    GlobalTheory.Mean4O.Cover.ThroughFibre.exists_algPt_through F Y V p hp W hW U x hxU hx
  obtain ⟨-, s, hs⟩ := hval v hres e y hyW z yt hzy hc hU
  refine ⟨s, ?_⟩
  set c := yt (IsLocalRing.closedPoint e.O) with hcdef
  have hcU : c ∈ U := hU trivial
  have hpx : (p : 𝓞 F) ∈ (V.p x).asIdeal := by
    by_contra h
    exact hx ((GlobalTheory.Mean4O.Cover.RegOverP.isUnit_natCast_stalk_iff V x p).2 h)
  have hle : (V.p x).asIdeal ≤ (V.p c).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).2 (hsp.map V.p.continuous)
  have hnc : ¬ IsUnit (p : V.X.presheaf.stalk c) := fun h =>
    (GlobalTheory.Mean4O.Cover.RegOverP.isUnit_natCast_stalk_iff V c p).1 h (hle hpx)
  have hreg : RegAt c (f s) :=
    GlobalTheory.Mean4O.Cover.RegOverP.regAt_of_values_over F Y V p hp W hW U (f s) (fun z' hz' => hgen s z' hz')
      (fun v' hv' e' y' hy' z' yt' h1 h2 h3 => (hval v' hv' e' y' hy' z' yt' h1 h2 h3).1 s) c hcU hnc
  have hs' : e.w (valAt (spMap e.O.subtype ≫ yt) (f s)) = 1 := by rw [hc]; exact hs
  exact GlobalTheory.NormExt.unitAt_of_specializes hsp (unitAt_of_w_valAt_eq_one e yt hreg hs')
end GlobalTheory.Mean4O.Cover.MaxUnit
