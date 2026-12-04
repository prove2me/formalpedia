-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.Polar.muCD_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:29:59.015144+00:00
-- url     : https://prove2.me/submissions/bad627fe-f063-4678-aa71-43eef1a4e8e9

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_3a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarInv
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDen
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_d4.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_muPolar_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open ReciprocityTheory.ChartRestriction.DS (PCoord pmat Jac dk muCD cPQ polarM)
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.Polar
variable {n : ℕ}
namespace GlobalTheory.PsCo.Pc3.Polar
theorem _root_.solution (ε : Fin n → Bool) : (muCD ε).IsInvInvariant := by
  show (ENNReal.ofReal (cPQ ε) • ReciprocityTheory.ChartRestriction.DS.muPolar ε).IsInvInvariant
  constructor
  show Measure.map (fun x => x⁻¹) (ENNReal.ofReal (cPQ ε) • ReciprocityTheory.ChartRestriction.DS.muPolar ε) =
    ENNReal.ofReal (cPQ ε) • ReciprocityTheory.ChartRestriction.DS.muPolar ε
  rw [Measure.map_smul, ReciprocityTheory.ChartRestriction.DS.muPolar_inv ε]
end GlobalTheory.PsCo.Pc3.Polar
