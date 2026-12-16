-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HCCusp.QuadGelf.gv_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:29:24.569597+00:00
-- url     : https://prove2.me/submissions/69d8dfab-a98f-41dc-aeb8-fce37ac9084e

import Mathlib
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Definitions.hex_d5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefinite
import Definitions.hex_a3.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraSpannedByCompactAndFrame
import Theorems.hex_20.hex_4c.Thm_GlobalTheory_CompanionTheory_HCCusp_QuadGelf_cj_single
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCCusp GlobalTheory.CompanionTheory.HCCusp.QuadGelf
open GlobalTheory.UnitaryLieComplexification
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.HCCusp.QuadGelf
theorem _root_.solution (e : Fin n → Bool) (a b : Fin n) :
    gv e (a, b, true) = (1 / 2 : ℂ) • (single a b 1 + cj (Formalism.REAL.Jm e) (single a b 1)) := by
  rw [cj_single, gv, if_pos rfl, sub_eq_add_neg]
end GlobalTheory.CompanionTheory.HCCusp.QuadGelf
