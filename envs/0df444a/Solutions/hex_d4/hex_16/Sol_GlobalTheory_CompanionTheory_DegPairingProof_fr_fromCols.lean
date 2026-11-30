-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.fr_fromCols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:33:46.917136+00:00
-- url     : https://prove2.me/submissions/38f6d344-604b-404b-9c74-1f86cee30684

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_a9.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_map_fromCols__79a5a73792f4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution (x : GA E n) {κ₀ κ₁ : Type} (B : Matrix (Fin n) κ₀ E) (A : Matrix (Fin n) κ₁ E) :
    fr x (fromCols B A) = fromCols (fr x B) (fr x A) := by
  unfold fr
  rw [map_fromCols', Matrix.mul_fromCols]
end GlobalTheory.CompanionTheory.DegPairingProof
