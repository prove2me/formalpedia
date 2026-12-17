-- Prove2me | Theorems.hex_34.hex_c6.Thm_GlobalTheory_ShFam_Hor_LogCh_exists_framed_of_chart
-- name    : GlobalTheory.ShFam.Hor.LogCh.exists_framed_of_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:30:58.362481+00:00
-- url     : https://prove2.me/theorems/34c6f9c4-1f36-5434-b9f1-5e26b16e6f35
-- title:
--   Log Ch: exists framed of chart
-- statement:
--   The Log Ch construction uses the exists framed of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFramedChartExponentialToroidalModel.lean#L263-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFramedChartExponentialToroidalModel.lean#L263-L335

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSncCoordinatesComplexPointSmoothVarietyStatement
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIndependentBasisLatticeFamilyStatement
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFibreExponentialsNearCentreStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamilyStatement
import Definitions.hex_75.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartRescaleFrameChangeStatement
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open Metric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {σ : c.F →+* ℂ}

theorem GlobalTheory.ShFam.Hor.LogCh.exists_framed_of_chart {n a : ℕ} (e0 : OpenPartialHomeomorph (CxPts (genStr Z) σ) (Fin n → ℂ))
    (h0t : (0 : Fin n → ℂ) ∈ e0.target) (hhol : ∀ j, HolAlong e0.source fun x => e0 x j)
    (hsymm : IsHolTo e0.target (fun z => (e0.symm z).1))
    (hbd : ∀ x ∈ e0.source, Inner x ↔ ∀ k : Fin n, (k : ℕ) < a → e0 x k ≠ 0) :
    ∃ (g r₀ : ℕ) (e : OpenPartialHomeomorph (CxPts (genStr Z) σ) (Fin n → ℂ)) (ex : ExpMaps Z σ g)
      (ζ : (Fin n → ℂ) → Fin r₀ → Fin g → ℂ), e0.symm 0 ∈ e.source ∧ e (e0.symm 0) = 0 ∧ IsExpChart e ex ∧
      (∀ x ∈ e.source, Inner x ↔ ∀ k : Fin n, (k : ℕ) < a → e x k ≠ 0) ∧ Function.Surjective (ex (e0.symm 0)) ∧
      AnalyticOnNhd ℂ ζ (ball 0 1) ∧ (∀ z ∈ ball (0 : Fin n → ℂ) 1, LinearIndependent ℝ (ζ z)) ∧
      (∀ z ∈ ball (0 : Fin n → ℂ) 1, ∀ i, ex (e.symm z) (ζ z i) = 1) ∧
      IsLatBasis {w | ex (e0.symm 0) w = 1} (ζ 0) ∧ (∃ C : ℝ, ∀ z ∈ ball (0 : Fin n → ℂ) 1, ‖ζ z‖ ≤ C) ∧
      ∀ j : Fin g, ∃ i, ∀ z ∈ ball (0 : Fin n → ℂ) 1, ζ z i = Pi.single j 1 := by sorry
