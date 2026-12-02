-- Prove2me | solution 1 for GlobalTheory.SnMass.NEntry.haarLie_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:07:57.391185+00:00
-- url     : https://prove2.me/submissions/321b8995-ef93-4848-b75b-4e80c3f3fb88

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Definitions.hex_0d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinates
import Theorems.hex_29.hex_01.Thm_GlobalTheory_SnMass_NEntry_glue_mp
import Theorems.hex_e9.hex_46.Thm_GlobalTheory_SnMass_NEntry_nCoords_coord
import Theorems.hex_96.hex_cf.Thm_GlobalTheory_SnMass_NEntry_tri_bij
import Theorems.hex_75.hex_b8.Thm_GlobalTheory_SnMass_NEntry_cont_nCoords
import Theorems.hex_b4.hex_7e.Thm_GlobalTheory_SnMass_NEntry_entries_mp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_f9.hex_5f.Thm_GlobalTheory_Amp_NCoord_coord_homeo
import Theorems.hex_6a.hex_ed.Thm_GlobalTheory_T_haarLie_isHaarOn_unipotentRadical
import Theorems.hex_07.hex_b0.Thm_GlobalTheory_T_haar_lie_nilpotent_eq_lebesgue
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.SnMass
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.NEntry
variable {k r : ℕ}
namespace GlobalTheory.SnMass.NEntry
theorem _root_.solution : ∀ (k r : ℕ), IsHaarOn (Nset k r) (haarLie (Nset k r) 1) ∧
    Set.InjOn (nCoords k r) {x | Matrix.of x ∈ Nset k r} ∧
    Set.SurjOn (nCoords k r) {x | Matrix.of x ∈ Nset k r} Set.univ ∧
    (haarLie (Nset k r) 1).map (nCoords k r) = (2 : ℝ≥0∞) ^ (r * (r - 1) + r * (k + 1)) • volume := by
  intro k r
  obtain ⟨hbij, hΦ, -⟩ := NCoord.coord_homeo k r
  refine ⟨GlobalTheory.T.haarLie_isHaarOn_unipotentRadical k r 1 one_pos ENNReal.one_lt_top, fun x hx y hy h => ?_, fun y _ => ?_, ?_⟩
  · obtain ⟨q, -, hq⟩ := hbij.surjOn hx
    obtain ⟨q', -, hq'⟩ := hbij.surjOn hy
    obtain rfl : Matrix.of.symm (NHaar.coord k r q) = x := hq
    obtain rfl : Matrix.of.symm (NHaar.coord k r q') = y := hq'
    rw [nCoords_coord, nCoords_coord, Prod.mk.injEq] at h
    have h1 := glue_mp.2.1 h.1
    rw [Prod.mk.injEq] at h1
    have h2 : tri q.1 q.2 = tri q'.1 q'.2 := Prod.ext h1.2 h.2
    rw [h1.1] at h2
    rw [show q = q' from Prod.ext h1.1 ((tri_bij _).1 h2)]
  · obtain ⟨⟨x, C⟩, hx⟩ := glue_mp.2.2 y.1
    obtain ⟨q, hq⟩ := (tri_bij x).2 (C, y.2)
    refine ⟨Matrix.of.symm (NHaar.coord k r (x, q)), hbij.mapsTo (Set.mem_univ (x, q)), ?_⟩
    rw [nCoords_coord, hq, hx]
  · have hΦ' : Continuous fun q => (Matrix.of.symm (NHaar.coord k r q) : Mt k r) := hΦ
    rw [GlobalTheory.T.haar_lie_nilpotent_eq_lebesgue, Measure.map_smul, add_comm (r * (k + 1)), lebN, Measure.map_map cont_nCoords.measurable hΦ'.measurable]
    exact congrArg _ entries_mp.map_eq
end GlobalTheory.SnMass.NEntry
