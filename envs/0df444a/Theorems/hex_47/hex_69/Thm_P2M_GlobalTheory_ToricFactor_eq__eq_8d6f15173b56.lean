-- Prove2me | Theorems.hex_47.hex_69.Thm_P2M_GlobalTheory_ToricFactor_eq__eq_8d6f15173b56
-- name    : P2M_GlobalTheory_ToricFactor_eq__eq_8d6f15173b56
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:34:09.605799+00:00
-- url     : https://prove2.me/theorems/4769a132-4eb5-479b-a1a2-cd2d73a092a1
-- title:
--   P2 M Global Theory Toric Factor eq  eq 8d6f15173b56: P2 M Global Theory Toric Factor eq  eq 8d6f15173b56
-- statement:
--   The P2 M Global Theory Toric Factor eq  eq 8d6f15173b56 construction uses the P2 M Global Theory Toric Factor eq  eq 8d6f15173b56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L321-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L321-L342

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_GlobalTheory_ToricFactor_eq__eq_8d6f15173b56 (i : X.Tw) (k : ℕ) (x : (X.O i)ˣ) (t : (X.Ok i k)ˣ) (w : X.O i) (q : ℕ) {s : ℤ} (hs : 0 ≤ s)
    (hw : w * (q : X.O i) ^ s.toNat = 1) :
    eq' (kMap X i k (algebraMap (X.O i) (FractionRing (X.O i)) x) *
        algebraMap (X.Ok i k) (FractionRing (X.Ok i k)) (t : X.Ok i k))
      (((q : ℕ) : FractionRing (X.Ok i k)) ^ (-s)) q =
    algebraMap (X.Ok i k) (FractionRing (X.Ok i k))
      (eR (algebraMap (X.O i) (X.Ok i k) x * t) (algebraMap (X.O i) (X.Ok i k) (x⁻¹ : (X.O i)ˣ) * (t⁻¹ : (X.Ok i k)ˣ))
        (algebraMap (X.O i) (X.Ok i k) w) q) := by sorry

alias «GlobalTheory».«ToricFactor».«eq'_eq» := P2M_GlobalTheory_ToricFactor_eq__eq_8d6f15173b56
