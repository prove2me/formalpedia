-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_eq_886133ce8e1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:04:15.726697+00:00
-- url     : https://prove2.me/submissions/a1af1596-e7c7-4bdf-bf5c-a8c2f657f0f0

import Mathlib
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_c2.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsAlgebraicAdjoinRangeIff
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_ae.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKrullDimMatAct
import Theorems.hex_e7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_le_1ea03f78737b
import Theorems.hex_a5.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isInvMat_mul
import Theorems.hex_0f.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_matAct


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
open GroundTheory.Heights₂.Heights.HilbertSamuel.KrullDimMatAct
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KrullDimMatAct
theorem _root_.solution {B : Matrix J J ℚ} (hB : IsInvMat B) (x : J → Ω) :
    coneAdjoinQ (matAct B x) = coneAdjoinQ x := by
  classical
  obtain ⟨B', _, hB'B⟩ := isInvMat_mul hB
  refine le_antisymm (coneAdjoinQ_matAct_le B x) ?_
  have h := coneAdjoinQ_matAct_le B' (matAct B x)
  rwa [matAct_matAct hB'B] at h
end GroundTheory.Heights₂.Heights.HilbertSamuel.KrullDimMatAct
