-- Prove2me | Theorems.hex_20.hex_8a.Thm_GlobalTheory_Cyc_map_mem_FonD
-- name    : GlobalTheory.Cyc.map_mem_FonD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:09:25.686125+00:00
-- url     : https://prove2.me/theorems/208aa561-db1b-5b36-a0db-70a1f7b69553
-- title:
--   Cyc: map mem Fon D
-- statement:
--   The Cyc construction uses the map mem Fon D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L658-L668
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L658-L668

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}
variable {P : LocPrime l} {AI : LocAinf l P} {K LL : FinExt l}
  {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} {T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)}

theorem GlobalTheory.Cyc.map_mem_FonD {T' : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)} (f : ↥T.L.T →ₗ[↥(OL LL)] ↥T'.L.T)
    (hf : ∀ g t, f (T.actT g t) = T'.actT g (f t)) {z : TW (RW LL) T} (hz : z ∈ FonD AI K LL io T) :
    TensorProduct.map (LinearMap.id : RW LL →ₗ[↥(OL LL)] RW LL) f z ∈ FonD AI K LL io T' := by sorry
