-- Prove2me | solution 1 for MainStatements.Tam.num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:24:15.528755+00:00
-- url     : https://prove2.me/submissions/304af3bf-5b28-466f-beb4-1242df45a76b

import Definitions.hex_2d.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_TubeSt
import Definitions.hex_e9.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_UpperFactors_FactorUpper
import Theorems.hex_2a.hex_16.Thm_MainStatements_Tam_N_factor_lower
import Theorems.hex_e8.hex_93.Thm_MainStatements_Tam_N_factor_upper
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CoverGlue_mem_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open GlobalTheory.CovTop.VolUp
open scoped ENNReal
noncomputable section
open MainStatements MainStatements.Tam
namespace MainStatements.Tam
theorem _root_.solution : NumSt := by
  intro r hr
  constructor
  · have e : ((r : ℝ) ^ (r ^ 2))⁻¹ = ∏ _i ∈ Finset.range r, ((r : ℝ) ^ r)⁻¹ := by
      rw [Finset.prod_const, Finset.card_range, inv_pow, ← pow_mul, sq]
    rw [e]
    unfold ReciprocityTheory.ChartRestriction.DS.volU
    exact Finset.prod_le_prod (fun i _ => by positivity)
      (fun i hi => MainStatements.Tam.N.factor_lower r i (Finset.mem_range.mp hi))
  · have e : (13 : ℝ) ^ (r ^ 2) = ∏ _i ∈ Finset.range r, (13 : ℝ) ^ r := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, sq]
    rw [e]
    unfold ReciprocityTheory.ChartRestriction.DS.volU
    exact Finset.prod_le_prod (fun i _ => by positivity)
      (fun i hi => MainStatements.Tam.N.factor_upper r i (Finset.mem_range.mp hi))
end MainStatements.Tam
