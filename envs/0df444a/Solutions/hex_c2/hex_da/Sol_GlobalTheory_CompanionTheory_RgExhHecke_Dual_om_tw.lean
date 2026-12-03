-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.Dual.om_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:10:20.533378+00:00
-- url     : https://prove2.me/submissions/41ebd07d-7c4e-483c-a154-9df2352f19db

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_cc.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantEquality
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_c0.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InfinitesimalCharacterStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_35.hex_51.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeDualityFacts
import Theorems.hex_e6.hex_13.Thm_GlobalTheory_CompanionTheory_RgExhHecke_StepCharPf_Rs_ext
import Theorems.hex_ad.hex_1c.Thm_GlobalTheory_T_QuantumDeterminantEquality
import Theorems.hex_2f.hex_a5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_eeVd_apply__ec28e3696ecf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.Dual
open _root_.CompanionTheory.RgExh _root_.CompanionTheory.RgExh.Hk Formalism.REAL ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgExhHecke.Dual
theorem _root_.solution (X : GMod n) : om (tw X) = omD X := by
  refine LinearMap.ext fun (u : Fin n → X.V) => funext fun b => ?_
  show ∑ a, (-X.E b a) (u a) = eeVd X.E u b
  rw [eeVd_apply']
  simp
end GlobalTheory.CompanionTheory.RgExhHecke.Dual
