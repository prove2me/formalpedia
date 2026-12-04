-- Prove2me | solution 1 for GlobalTheory.CuspDecay.Model.exists_theta_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:01:18.346754+00:00
-- url     : https://prove2.me/submissions/ba5f22a4-dd9b-44ff-b2bd-6b8d3adb8aae

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_9f.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsCuspFunOnePlane_54a59303c9798c82
import Theorems.hex_92.hex_ea.Thm_GlobalTheory_AutFunCompare_isInfFam_iff
import Theorems.hex_e1.hex_1b.Thm_GlobalTheory_SmoothForms_RealPts_realPoints
import Theorems.hex_ae.hex_f2.Thm_GlobalTheory_SmoothForms_isExpFam_expInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDecay GlobalTheory.CuspDecay.Model
variable {D : D7}
namespace GlobalTheory.CuspDecay.Model
theorem _root_.solution (V : HSp D) : ∃ θ, IsInfFam (D := D) θ ∧ ∃ e, IsExpFam θ V e := by
  have h := (GlobalTheory.AutFunCompare.isInfFam_iff (D := D) _).2 rfl
  exact ⟨_, h, _, GlobalTheory.SmoothForms.isExpFam_expInf ((GlobalTheory.SmoothForms.RealPts.realPoints D).2 _ h V)⟩
end GlobalTheory.CuspDecay.Model
