-- Prove2me | solution 1 for GlobalTheory.PolFan.ConsMult.sat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:34:28.106665+00:00
-- url     : https://prove2.me/submissions/ebafd257-7333-40f0-8844-a9b75fa68fb3

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_a1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellMultiplicityPositiveCone
import Theorems.hex_d6.hex_43.Thm_GlobalTheory_PolFan_ConsMult_mem_sat
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.ConsMult
variable {M : Type} [AddCommGroup M]
namespace GlobalTheory.PolFan.ConsMult
theorem _root_.solution {E P : Submodule ℤ M} (hEP : E ≤ P) (hP : P ≤ sat E) : sat P = sat E := by
  ext x
  rw [mem_sat, mem_sat]
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨k, hk, h'⟩ := mem_sat.1 (hP h)
    exact ⟨k * n, mul_ne_zero hk hn, by rw [mul_smul]; exact h'⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, hEP h⟩
end GlobalTheory.PolFan.ConsMult
