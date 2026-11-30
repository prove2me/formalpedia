-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.map_lr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:35.118459+00:00
-- url     : https://prove2.me/submissions/ca6f7387-5110-40d8-a49a-398fd3a80186

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_4a.hex_e7.Thm_GlobalTheory_SnMass_RootUniq_mem_rootPat
import Theorems.hex_14.hex_32.Thm_GlobalTheory_SnMass_RootUniq_exists_mp
import Theorems.hex_af.hex_2c.Thm_GlobalTheory_SnMass_RootUniq_up_Uof
import Theorems.hex_95.hex_f5.Thm_GlobalTheory_SnMass_RootUniq_besselUnipotent_matrix_mul_three
import Theorems.hex_03.hex_4f.Thm_GlobalTheory_Amp_RootMove_continuous_lr
import Theorems.hex_40.hex_04.Thm_GlobalTheory_Amp_RootMove_measurable_rootCoords
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (p : Point ℂ (r + 1)) {g a b : Mat k r}
    (ha : a ∈ Nset k r) (hb : b ∈ Nset k r) {μ : Measure (Mt k r)} {c : ℝ≥0∞}
    (h0 : μ {x | Matrix.of x ∉ Rset k r g} = 0) (h1 : μ.map (rootCoords k r z p) = c • volume) :
    (μ.map (lr a b)).map (rootCoords k r z p) = c • volume := by
  obtain ⟨T, hT, hX⟩ := exists_mp p (up_Uof z ha) (up_Uof z hb)
  have hae : rootCoords k r z p ∘ lr a b =ᵐ[μ] T ∘ rootCoords k r z p := by
    refine measure_mono_null (fun x hx => show Matrix.of x ∉ Rset k r g from fun hx' => hx ?_) h0
    refine Eq.trans ?_ (hX _ (up_Uof z hx'.1))
    funext q
    exact besselUnipotent_matrix_mul_three hz ha hx'.1 hb _ _ ((mem_rootPat p q.1).1 q.2).1
  rw [Measure.map_map (measurable_rootCoords z p) (continuous_lr a b).measurable, Measure.map_congr hae,
    ← Measure.map_map hT.measurable (measurable_rootCoords z p), h1, Measure.map_smul, hT.map_eq]
end GlobalTheory.SnMass.RootUniq
