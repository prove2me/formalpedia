-- Prove2me | solution 1 for GlobalTheory.OrthFilt.isHomogeneous_vdm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T12:58:36.441954+00:00
-- url     : https://prove2.me/submissions/f3fffae3-33fc-4cf1-89f6-30efc5d1073a

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Definitions.hex_45.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyBundleMapSetup
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUniqueStatement
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDescendsSameValueStatement
import Definitions.hex_92.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagValuePreservedStatement
import Definitions.hex_33.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDualMetricIsometricStatement
import Definitions.hex_fd.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagValuePullbackCoverStatement
import Definitions.hex_02.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernPushForwardStatement
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernHeightStatement
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernCoverChainStatement
import Definitions.hex_79.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackStatement
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricFlagIsometryStatement
import Definitions.hex_69.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalEmbeddingAdaptedFlagStatement
import Definitions.hex_e5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericMapToModuliBaseStatement
import Definitions.hex_c6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMetricComparisonNormalBaseStatement
import Definitions.hex_b6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMetricIsometryNormalBaseStatement
import Definitions.hex_17.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionLineAdelesStatement
import Definitions.hex_95.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTermFormula
import Theorems.hex_ba.hex_66.Thm_GlobalTheory_OrthFilt_rename_vdm_unit
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_99.hex_ed.Thm_GlobalTheory_FlagCmp_card_low
import Theorems.hex_ce.hex_da.Thm_GlobalTheory_FlagCmp_isHomogeneous_vdm
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.MixDens GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrthFilt
open GlobalTheory.FlagFibre (Low)
namespace GlobalTheory.OrthFilt
theorem _root_.solution {κ : Type} {g : ℕ} (f : Fin g → κ) :
    (∏ i : Fin g, ∏ i' ∈ Finset.Ioi i, (MvPolynomial.X (f i') - MvPolynomial.X (f i) : MvPolynomial κ ℝ)).IsHomogeneous
      (g.choose 2) := by
  have h := (FlagCmp.isHomogeneous_vdm fun _ : Unit => g).rename_isHomogeneous (f := fun z : Σ _ : Unit, Fin g => f z.2)
  rwa [rename_vdm_unit, Fintype.card_sigma, Fintype.sum_unique, (FlagCmp.card_low g).2, ← Nat.choose_two_right] at h
end GlobalTheory.OrthFilt
