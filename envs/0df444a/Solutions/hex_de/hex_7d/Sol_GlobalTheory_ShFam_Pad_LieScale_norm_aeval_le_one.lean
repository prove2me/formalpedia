-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.LieScale.norm_aeval_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:46:08.283427+00:00
-- url     : https://prove2.me/submissions/ac18474b-98e2-4d06-b53f-38bd2ea9c690

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_b7.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeB
import Definitions.hex_b0.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeC
import Definitions.hex_c8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSlopeBoundsFrames
import Theorems.hex_ef.hex_6a.Thm_GlobalTheory_ShFam_Pad_LieScale_norm_sum_le_of_le
import Theorems.hex_42.hex_d5.Thm_P2M_GlobalTheory_ShFam_Pad_LieScale_norm_intCast_le_one__8ba1eafecbe8
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.PullbackSections
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.LieScale
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
namespace GlobalTheory.ShFam.Pad.LieScale
theorem _root_.solution (R : Polynomial ℤ) {z : C} (hz : ‖z‖ ≤ 1) : ‖Polynomial.aeval z R‖ ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine norm_sum_le_of_le _ _ zero_le_one fun i _ => ?_
  rw [zsmul_eq_mul, norm_mul, norm_pow]
  exact mul_le_one₀ (norm_intCast_le_one' _) (by positivity) (pow_le_one₀ (norm_nonneg _) hz)
end GlobalTheory.ShFam.Pad.LieScale
