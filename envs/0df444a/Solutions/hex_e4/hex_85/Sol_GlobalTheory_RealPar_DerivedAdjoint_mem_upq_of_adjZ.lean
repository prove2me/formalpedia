-- Prove2me | solution 1 for GlobalTheory.RealPar.DerivedAdjoint.mem_upq_of_adjZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:33.689246+00:00
-- url     : https://prove2.me/submissions/0cec0626-4499-414e-90bb-0623df8dfd15

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Theorems.hex_10.hex_9e.Thm_GlobalTheory_RealPar_DerivedAdjoint_Jm_mul_Jm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.DerivedAdjoint
variable {p q : ℕ}
namespace GlobalTheory.RealPar.DerivedAdjoint
theorem _root_.solution {X : Mat p q} (h : adjZ X = -X) : X ∈ upq p q := by
  unfold upq
  show Xᴴ * Jm p q + Jm p q * X = 0
  have key : Jm p q * adjZ X = Xᴴ * Jm p q := by
    unfold adjZ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul]
  rw [← key, h, Matrix.mul_neg, neg_add_cancel]
end GlobalTheory.RealPar.DerivedAdjoint
