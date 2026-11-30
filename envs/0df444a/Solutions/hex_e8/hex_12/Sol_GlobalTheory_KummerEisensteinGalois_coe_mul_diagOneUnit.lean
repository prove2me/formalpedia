-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.coe_mul_diagOneUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:43.047762+00:00
-- url     : https://prove2.me/submissions/df5b91a8-40cb-49f7-b08d-b8fcefee6937

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_63.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZpowCongrOfModEq
import Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PsumGaloisUnitPiece

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois
namespace GlobalTheory.KummerEisensteinGalois
theorem _root_.solution {R : Type} [CommRing R] (γ : GL (Fin 2) R) (b : Rˣ) (i : Fin 2) :
    ((γ * diagOneUnit b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i 0 = (γ : Matrix (Fin 2) (Fin 2) R) i 0 ∧
    ((γ * diagOneUnit b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i 1 = (γ : Matrix (Fin 2) (Fin 2) R) i 1 * b := by
  simp [diagOneUnit, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_diagonal]
end GlobalTheory.KummerEisensteinGalois
