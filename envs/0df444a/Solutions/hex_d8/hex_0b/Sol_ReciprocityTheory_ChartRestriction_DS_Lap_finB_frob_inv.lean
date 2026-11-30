-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.finB_frob_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:23:52.835157+00:00
-- url     : https://prove2.me/submissions/1343ff1d-f820-4cd8-8d50-a733852a833e

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Definitions.hex_c0.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrVGA
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_c1.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CayleyConjInvMemHermitianGroup
import Theorems.hex_5b.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_finB_frob_eq
import Theorems.hex_f4.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_finB_Jct
import Theorems.hex_70.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_finB_inv_eq
import Theorems.hex_e4.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_conjT
import Theorems.hex_e9.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_left
import Theorems.hex_d9.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_right
import Theorems.hex_4d.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_signature_matrix_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {g : Mat k r} (hg : g ∈ UJset ε) :
    frob g⁻¹ = frob g := by
  have hJ : (Formalism.REAL.Jm ε)ᴴ * Formalism.REAL.Jm ε = 1 := by rw [finB_Jct, signature_matrix_sq]
  rw [finB_frob_eq, finB_frob_eq, finB_inv_eq hg, S0.DecA.gN_right _ hJ, S0.DecA.gN_left _ hJ, S0.DecA.gN_conjT]
end ReciprocityTheory.ChartRestriction.DS.Lap
