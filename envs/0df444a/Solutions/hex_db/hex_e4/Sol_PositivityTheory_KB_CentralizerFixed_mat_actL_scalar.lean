-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.mat_actL_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:42:17.983164+00:00
-- url     : https://prove2.me/submissions/1ae41e7a-7f88-479f-9df4-fd5b750baca6

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
import Definitions.hex_49.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ActLEqOfScalar
import Theorems.hex_35.hex_a4.Thm_PositivityTheory_KB_CentralizerFixed_scalar_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (g : Gp L N) (c : InfinitePlace L → ℂ) (hc : ∀ w, c w ≠ 0)
    (hg : ∀ w, ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = Matrix.scalar (Fin N) (c w))
    (h : HS L N) (w : InfinitePlace L) :
    mat (actL g h) w = (((‖c w‖ ^ 2)⁻¹ : ℝ) : ℂ) • mat h w := by
  unfold actL actM
  simp only [LinearMap.coe_toContinuousLinearMap', coe_units_inv, LinearMap.coe_mk, AddHom.coe_mk,
    mat_mkHS]
  rw [hg w]
  exact scalar_conj (c w) (hc w) _
end PositivityTheory.KB.CentralizerFixed
