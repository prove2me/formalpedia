-- Prove2me | Theorems.hex_1a.hex_09.Thm_GlobalTheory_SymChart_exists_isBundleIso_of_gen
-- name    : GlobalTheory.SymChart.exists_isBundleIso_of_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:28:25.391591+00:00
-- url     : https://prove2.me/theorems/1a094695-06cb-546b-ae5c-89fc4d761abe
-- title:
--   Sym Chart: exists is Bundle Iso of gen
-- statement:
--   The Sym Chart construction uses the exists is Bundle Iso of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineBundlePeriodFraming.lean#L159-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineBundlePeriodFraming.lean#L159-L313

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineBundlePeriodFraming
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SymChart
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (transl per IsBundleIso mulPullFactor)
open MonObj
variable {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k} {σ : k →+* ℂ} {A : Over S}
  [GrpObj A] {g : ℕ} {h : VMetric p (omega A) g} {c : AlgChart p σ 1}
  {τ : V 1 → Matrix (Fin g) (Fin g) ℂ} {ex : Pt (V 1) g → CxPts (A.hom ≫ p) σ}

theorem GlobalTheory.SymChart.exists_isBundleIso_of_gen (H : IsPeriodChart h c τ ex) (L : HermLB (A.hom ≫ p))
    {j : Fl g → Pt (V 1) g → ℂ} {m : Pt (V 1) g → ℝ} (hF : IsFramed L c.e.target τ ex j m)
    (U : S.Opens)
    (t : LB.Gen (symLB A U L.B)) (ht : t.IsGen) :
    ∃ φ, IsBundleIso (c.e.target ∩ c.e.symm ⁻¹' ptsIn p σ U) τ (stdLat g)
      (mulPullFactor (-1) j) j φ := by sorry
