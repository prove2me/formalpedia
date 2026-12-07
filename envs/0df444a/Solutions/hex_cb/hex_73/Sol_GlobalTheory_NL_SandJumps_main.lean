-- Prove2me | solution 1 for GlobalTheory.NL.SandJumps.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:59:44.875143+00:00
-- url     : https://prove2.me/submissions/8d924927-8143-4f09-9aca-cb0be1632c84

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinf
import Definitions.hex_d1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityTensorAinfCoefficients
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_9b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComparisonHolds
import Theorems.hex_cc.hex_3c.Thm_GlobalTheory_NL_SandJumps_sand_exps
import Theorems.hex_98.hex_9d.Thm_GlobalTheory_NL_SandJumps_upper_exp
import Theorems.hex_42.hex_2f.Thm_GlobalTheory_NL_SandJumps_lower_exp
import Theorems.hex_2b.hex_f2.Thm_P2M_GlobalTheory_NL_SandJumps__A_X_e48e1b9471c3
import Theorems.hex_fc.hex_69.Thm_Bridge_TateSpanAlt_main
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_03.hex_25.Thm_GlobalTheory_FrobIntegralCoeff_frobenius_integrality_coeff
import Theorems.hex_6f.hex_90.Thm_GlobalTheory_HWL_IoLayer_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_6e.hex_04.Thm_GlobalTheory_T_wachLattice_heights_from_hodgeJumps
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.SandJumps
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.NL.SandJumps
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F), p5eL D.loc D.locA HW F := by
  intro D HW F Cm l _ K s LL h T M hh hT hJ
  haveI := ((D.loc l).PD K).finK₀
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  have hp : p5 ((HW l).W K s LL h) T M hh := GlobalTheory.T.wachLattice_heights_from_hodgeJumps D HW F Cm l K s LL h T M hh hT hJ
  obtain ⟨b⟩ := GlobalTheory.NL.N_basis D HW F l K s LL h T hT
  have hio := GlobalTheory.NL.IoXQ.main D HW F l K s LL h
  obtain ⟨-, -, -, -, hφ, -⟩ := hio
  have hx : φRW LL (inclR LL (((F l).E K s LL h).tie.io ((HW l).W K s LL h).X)) =
      inclR LL (((F l).E K s LL h).tie.io ((HW l).W K s LL h).X) *
        inclR LL (((F l).E K s LL h).tie.io ((HW l).W K s LL h).Q) := by
    rw [← hφ, φA_X, map_mul, map_mul]
  exact sand_exps _ (GlobalTheory.FrobIntegralCoeff.frobenius_integrality_coeff l LL) hx T hT b _ _
    (upper_exp T M hh hp) (lower_exp T M hh hp)
end GlobalTheory.NL.SandJumps
