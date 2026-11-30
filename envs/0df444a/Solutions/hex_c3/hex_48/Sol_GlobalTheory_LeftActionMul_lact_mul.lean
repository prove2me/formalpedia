-- Prove2me | solution 1 for GlobalTheory.LeftActionMul.lact_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:40.767156+00:00
-- url     : https://prove2.me/submissions/deeb6a9e-e9c7-49d8-bca2-7753eb20af2b

import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ContinuousIffCrdA
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_bd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InvariantProbabilityLatticeQuotientUniqueStatement
import Definitions.hex_88.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LactMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LeftActionMul
open ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.LeftActionMul
theorem _root_.solution {E : Type} [Field E] {r : ℕ} {Ψ : Finset (E →+* ℂ)} (δ δ' : GL (Fin r) E)
    (y : Frame Ψ r) : lact (δ * δ') y = lact δ (lact δ' y) := by
  funext τ
  have h1 : ((δ * δ' : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) =
      (δ : Matrix (Fin r) (Fin r) E) * (δ' : Matrix (Fin r) (Fin r) E) := Units.val_mul δ δ'
  have h2 : ((δ : Matrix (Fin r) (Fin r) E) * (δ' : Matrix (Fin r) (Fin r) E)).map τ.1 =
      (δ : Matrix (Fin r) (Fin r) E).map τ.1 * (δ' : Matrix (Fin r) (Fin r) E).map τ.1 :=
    Matrix.map_mul
  show ((δ * δ' : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat y τ =
    (δ : Matrix (Fin r) (Fin r) E).map τ.1 * mat (lact δ' y) τ
  rw [h1, h2, Matrix.mul_assoc]
  rfl
end GlobalTheory.LeftActionMul
