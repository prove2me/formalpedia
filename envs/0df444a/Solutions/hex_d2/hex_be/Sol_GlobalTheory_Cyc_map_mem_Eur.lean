-- Prove2me | solution 1 for GlobalTheory.Cyc.map_mem_Eur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:39:58.035025+00:00
-- url     : https://prove2.me/submissions/1fd5d2d6-790e-49c2-97cb-5f8f2603e966

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_19.hex_64.Thm_GlobalTheory_Cyc_map_mem_clAlg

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
variable (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l)
variable {io}
namespace GlobalTheory.Cyc
theorem _root_.solution (σ : WCb l →ₐ[ℤ_[l]] WCb l) (hσ : ∀ x ∈ E0 io, σ x ∈ E0 io) {x : WCb l}
    (hx : x ∈ Eur io) : σ x ∈ Eur io := by
  refine map_mem_clAlg (σ : WCb l →+* WCb l) (fun y hy => ?_) hx
  refine (Algebra.adjoin_le (S := (Eur io).comap σ) ?_) hy
  rintro y ⟨f, hf, hc, h0, hu⟩
  refine simpleRoots_subset_Eur io ⟨f.map (σ : WCb l →+* WCb l), hf.map _, fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact hσ _ (hc i)
  · have := Polynomial.eval_map_apply (f := (σ : WCb l →+* WCb l)) (p := f) y
    rw [h0, map_zero] at this
    exact this
  · have := Polynomial.eval_map_apply (f := (σ : WCb l →+* WCb l)) (p := f.derivative) y
    rw [Polynomial.derivative_map]
    exact this ▸ hu.map _
end GlobalTheory.Cyc
