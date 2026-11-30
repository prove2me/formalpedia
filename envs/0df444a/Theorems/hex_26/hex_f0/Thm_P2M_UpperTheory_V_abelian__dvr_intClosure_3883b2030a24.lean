-- Prove2me | Theorems.hex_26.hex_f0.Thm_P2M_UpperTheory_V_abelian__dvr_intClosure_3883b2030a24
-- name    : P2M_UpperTheory_V_abelian__dvr_intClosure_3883b2030a24
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:51.002054+00:00
-- url     : https://prove2.me/theorems/26f0c122-1bbe-4386-986d-d6eab7d580a3
-- title:
--   P2 M Upper Theory V abelian  dvr int Closure 3883b2030a24: P2 M Upper Theory V abelian  dvr int Closure 3883b2030a24
-- statement:
--   The P2 M Upper Theory V abelian  dvr int Closure 3883b2030a24 construction uses the P2 M Upper Theory V abelian  dvr int Closure 3883b2030a24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/DvrIntClosure.lean#L24-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/DvrIntClosure.lean#L24-L64

import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
import Definitions.hex_5a.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_DvrIntClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsLocalRing UpperTheory.V.abelian₂
open IsDiscreteValuationRing (addVal)
open scoped Pointwise TensorProduct Topology

theorem P2M_UpperTheory_V_abelian__dvr_intClosure_3883b2030a24 :
    ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [Algebra ℚ_[l] K] [Algebra ℤ_[l] K] [IsScalarTower ℤ_[l] ℚ_[l] K]
      [FiniteDimensional ℚ_[l] K],
      IsDiscreteValuationRing (integralClosure ℤ_[l] K) ∧ Module.Finite ℤ_[l] (integralClosure ℤ_[l] K) ∧
        IsFractionRing (integralClosure ℤ_[l] K) K := by sorry

alias «UpperTheory».«V».«abelian₂».«dvr_intClosure» := P2M_UpperTheory_V_abelian__dvr_intClosure_3883b2030a24
