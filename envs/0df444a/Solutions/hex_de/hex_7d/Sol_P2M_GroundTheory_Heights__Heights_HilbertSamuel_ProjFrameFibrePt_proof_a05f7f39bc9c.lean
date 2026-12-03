-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_proof_a05f7f39bc9c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:34:49.871157+00:00
-- url     : https://prove2.me/submissions/d47b5851-750b-4ce8-a3a7-8272d2e6cc1e

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
import Theorems.hex_25.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_x__frame_ne_zero_ac3efa157388
import Theorems.hex_77.hex_39.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_ratio_isIntegral_702286c5a46b
import Theorems.hex_a8.hex_17.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_transcendental_frame_6dec4cabb6e1
import Theorems.hex_7c.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartRankAdjoin_proof_6c9e7d5dfa01
import Theorems.hex_e9.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_GenericPointExists_proof_ea6d93ea06df
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_d7.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_OneBlockPointDeg_proof_1e1e307e1416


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open ProjFrameFibrePt
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ProjFrameFibrePt
theorem _root_.solution : ProjFrameFibrePt.Statement := by
  intro D Ω _ _ κ _ x e _ hF G
  classical
  have hk₀ : (Sum.inl () : Unit ⊕ Unit) ∉ Set.range (Sum.inr : Unit → Unit ⊕ Unit) := by
    rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
  let k₀ : FibreBlock (Sum.inr : Unit → Unit ⊕ Unit) := ⟨Sum.inl (), hk₀⟩
  have hK : ∀ k : FibreBlock (Sum.inr : Unit → Unit ⊕ Unit), k = k₀ := by
    rintro ⟨(w' | w'), h⟩
    · cases w'; rfl
    · exact absurd ⟨w', rfl⟩ h
  let w : (Σ k : FibreBlock (Sum.inr : Unit → Unit ⊕ Unit),
      fibreIdx (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1)))) Sum.inr k) → G.Φ' := fun q => G.x' ⟨q.1.1, q.2⟩
  let c := ProjFrameGraph.fibreChart (κ := κ) (ι₂ := GlobalTheory (Fin (D + 1))) (e 0).2
  have hrat : ∀ q, IsIntegral G.Φ (w q / w ⟨k₀, c k₀⟩) := by
    rintro ⟨⟨(w' | w'), h⟩, j⟩
    · cases w'; exact ratio_isIntegral G hF j
    · exact absurd ⟨w', rfl⟩ h
  have hfin : Module.Finite G.Φ (Algebra.adjoin G.Φ (Set.range fun p => w p / w ⟨k₀, c k₀⟩)) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by rintro _ ⟨q, rfl⟩; exact hrat q)
  have htr : Transcendental (Algebra.adjoin G.Φ (Set.range fun p => w p / w ⟨k₀, c k₀⟩)) (w ⟨k₀, c k₀⟩) := by
    have : Algebra.IsAlgebraic G.Φ (Algebra.adjoin G.Φ (Set.range fun p => w p / w ⟨k₀, c k₀⟩)) :=
      Algebra.IsAlgebraic.of_finite _ _
    exact (transcendental_frame G hF).extendScalars _
  exact (OneBlockPointDeg.proof G.Φ G.Φ' (FibreBlock (Sum.inr : Unit → Unit ⊕ Unit)) _ k₀ hK w c
    (x'_frame_ne_zero G hF) hfin htr).1
end ProjFrameFibrePt
end GroundTheory.Heights₂.Heights.HilbertSamuel
