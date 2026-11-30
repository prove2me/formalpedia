-- Prove2me | solution 1 for GlobalTheory.ToricFactor.residue_pow_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:57:13.405563+00:00
-- url     : https://prove2.me/submissions/75ab485a-4843-4f53-bafd-d9187052f5b3

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}
namespace GlobalTheory.ToricFactor
theorem _root_.solution (i : X.Tw) {M : ℕ} (hM : 1 ≤ M) :
    ((X.l i ^ M : ℕ) : IsLocalRing.ResidueField (X.O i)) = 0 := by
  have : ((X.l i : ℕ) : IsLocalRing.ResidueField (X.O i)) = 0 := by
    rw [← map_natCast (IsLocalRing.residue (X.O i)), IsLocalRing.residue_eq_zero_iff]
    exact X.O_l i
  rw [Nat.cast_pow, this, zero_pow (by omega)]
end GlobalTheory.ToricFactor
