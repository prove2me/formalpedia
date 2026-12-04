-- Prove2me | Theorems.hex_3b.hex_7a.Thm_GlobalTheory_Cyc_tmul_mem_EurT
-- name    : GlobalTheory.Cyc.tmul_mem_EurT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:11:07.222878+00:00
-- url     : https://prove2.me/theorems/3b7a713e-1d45-52fb-929d-9d3298ef0a17
-- title:
--   Cyc: tmul mem Eur T
-- statement:
--   The Cyc construction uses the tmul mem Eur T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L562-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L562-L564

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
variable {G : Type} [Group G] [TopologicalSpace G]
variable {LL : FinExt l} {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} {T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)}

theorem GlobalTheory.Cyc.tmul_mem_EurT {w : WCb l} (hw : w ∈ Eur io) (t : ↥T.L.T) :
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w) ⊗ₜ[↥(OL LL)] t ∈ EurT LL io T := by sorry
