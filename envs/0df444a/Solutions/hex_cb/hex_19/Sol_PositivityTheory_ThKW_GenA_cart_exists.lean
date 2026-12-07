-- Prove2me | solution 1 for PositivityTheory.ThKW.GenA.cart_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:26.910783+00:00
-- url     : https://prove2.me/submissions/b29ed03b-5460-4d31-80e3-de7a32505672

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflectionStatement
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_6a.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGenA
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_Mem_ThetaNonzero_exists_isCartanInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct Matrix Kronecker Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix Formalism.IndefR.DatumF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.GenA
namespace PositivityTheory.ThKW.GenA
theorem _root_.solution {k : ℕ} (G : Matrix (Fin k) (Fin k) ℂ) (hG : Gᴴ = G) (hd : G.det ≠ 0) (r : ℝ) (hr : r ≠ 0) :
    ∃ s, Formalism.IndefR.Datum.IsCartanInv ((r : ℂ) • G) s := by
  refine GlobalTheory.Mem.ThetaNonzero.exists_isCartanInv ?_ (isUnit_iff_ne_zero.2 ?_)
  · show ((r : ℂ) • G)ᴴ = (r : ℂ) • G
    rw [conjTranspose_smul, hG, Complex.star_def, Complex.conj_ofReal]
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hr)) hd
end PositivityTheory.ThKW.GenA
