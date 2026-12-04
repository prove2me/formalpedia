-- Prove2me | Theorems.hex_29.hex_e9.Thm_GlobalTheory_Cyc_map_mem_EurT
-- name    : GlobalTheory.Cyc.map_mem_EurT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:08:45.178856+00:00
-- url     : https://prove2.me/theorems/29e92440-dd2b-5a88-875d-2680a2883679
-- title:
--   Cyc: map mem Eur T
-- statement:
--   The Cyc construction uses the map mem Eur T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L566-L574
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L566-L574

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

theorem GlobalTheory.Cyc.map_mem_EurT {T' : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)} (σ : WCb l →ₐ[ℤ_[l]] WCb l)
    (hσ : ∀ x ∈ Eur io, σ x ∈ Eur io) (f : ↥T.L.T →ₗ[↥(OL LL)] ↥T'.L.T) {z : TW (RW LL) T}
    (hz : z ∈ EurT LL io T) :
    TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id ↥(OL LL) ↥(OL LL)) σ).toLinearMap f z ∈
      EurT LL io T' := by sorry
