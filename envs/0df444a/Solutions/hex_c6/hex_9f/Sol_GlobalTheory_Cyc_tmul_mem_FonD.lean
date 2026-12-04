-- Prove2me | solution 1 for GlobalTheory.Cyc.tmul_mem_FonD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:18.378237+00:00
-- url     : https://prove2.me/submissions/6d429a56-e7a2-450f-9d2e-75bd64e5a3fc

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_3b.hex_7a.Thm_GlobalTheory_Cyc_tmul_mem_EurT
import Theorems.hex_2a.hex_34.Thm_GlobalTheory_Cyc_mem_FonD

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
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.Cyc
theorem _root_.solution {w : WCb l} (hw : w ∈ Eur io)
    (hwH : ∀ g : ↥(GK K), P.χQ (g : GQ l) = 1 → AI.actWCbHom (g : GQ l) w = w) {t : ↥T.L.T}
    (ht : ∀ g : ↥(GK K), P.χQ (g : GQ l) = 1 → T.actT g t = t) :
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w) ⊗ₜ[↥(OL LL)] t ∈ FonD AI K LL io T :=
  mem_FonD.2 ⟨tmul_mem_EurT hw t, fun g hg => by
    have h1 : AI.gRW LL (g : GQ l) ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w) = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w :=
      (Algebra.TensorProduct.map_tmul _ _ 1 w).trans (congrArg ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] ·) (hwH g hg))
    exact (TensorProduct.map_tmul _ _ _ t).trans (congrArg₂ (· ⊗ₜ[↥(OL LL)] ·) h1 (ht g hg))⟩
end GlobalTheory.Cyc
