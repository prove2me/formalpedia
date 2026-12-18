-- Prove2me | Theorems.hex_18.hex_ab.Thm_GlobalTheory_HtAddCx_log_comb
-- name    : GlobalTheory.HtAddCx.log_comb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:36:22.896383+00:00
-- url     : https://prove2.me/theorems/18ab9194-5187-5660-8ef6-e3e52bc0f625
-- title:
--   Ht Add Cx: log comb
-- statement:
--   The Ht Add Cx construction uses the log comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogMetricNormDivisorSum.lean#L92-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogMetricNormDivisorSum.lean#L92-L106

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqnRatio
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightOfInducedBundle
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_c3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetsOfParOf
import Definitions.hex_ef.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricNormDivisorSum
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CategoryTheory AlgebraicGeometry IsDedekindDomain GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Classical GlobalTheory.HtAdd
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtAddCx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} {Y : FlagCpt Z e} {σ : F →+* ℂ} (G : EigMet Z (embOf e σ))
  {p : Y.Y.pts σ}

theorem GlobalTheory.HtAddCx.log_comb {ι : Type} (s : Finset ι) (m : ι → Letter Dw → ℤ) (a : ι → Y.Y.Fnˣ) (k : ι → ℤ)
    (h : ∀ i, p ∈ Var.eqnSet σ (divOf Y (m i)) (a i)) {n : Letter Dw → ℤ} (hn : n = ∑ i ∈ s, k i • m i) {b : Y.Y.Fnˣ}
    (hb : p ∈ Var.eqnSet σ (divOf Y n) b) :
    Real.log ((Y.met G n).h b p) / 2 = ∑ i ∈ s, (k i : ℝ) * (Real.log ((Y.met G (m i)).h (a i) p) / 2) +
      Real.log ‖ratVal (((∏ i ∈ s, a i ^ k i) * b⁻¹ : Y.Y.Fnˣ) : Y.Y.Fn) p‖ := by sorry
