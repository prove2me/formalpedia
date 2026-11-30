-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_proof_354d08296a86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:51:19.37454+00:00
-- url     : https://prove2.me/submissions/bc8f6efd-9304-450f-86b4-9d7a329db18f

import Mathlib
import Definitions.hex_8a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatioFieldDeg
import Definitions.hex_13.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatioFieldDeg
import Theorems.hex_81.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_isDomain_quot_2484c5dfcaee
import Theorems.hex_92.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_charZero_frac_380f84101aa7
import Theorems.hex_79.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_projDeg_eq_995d76f81124
import Theorems.hex_ff.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_projDeg_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatioFieldDeg
variable {ι : Type}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RatioFieldDeg
theorem _root_.solution : RatioFieldDeg.Statement := by
  intro ι E₁ E₂ _ _ _ _ u v D e h
  have : IsDomain (MvPolynomial ι ℤ ⧸ coordIdeal ℤ u) := isDomain_quot u _ rfl
  have : CharZero (FractionRing (MvPolynomial ι ℤ ⧸ coordIdeal ℤ u)) := charZero_frac u _ rfl
  rw [projDeg_eq (coordIdeal ℤ u) u rfl e, projDeg_eq (coordIdeal ℤ u) v h.symm e]
end GroundTheory.Heights₂.Heights.HilbertSamuel.RatioFieldDeg
