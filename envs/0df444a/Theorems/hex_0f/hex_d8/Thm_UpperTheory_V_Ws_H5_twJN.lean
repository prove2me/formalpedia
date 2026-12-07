-- Prove2me | Theorems.hex_0f.hex_d8.Thm_UpperTheory_V_Ws_H5_twJN
-- name    : UpperTheory.V.Ws.H5.twJN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:35:47.508763+00:00
-- url     : https://prove2.me/theorems/0fd85b85-7792-58b8-80b0-7120fd7619dd
-- title:
--   H5: tw JN
-- statement:
--   The H5 construction uses the tw JN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/LcOfKer.lean#L28-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/LcOfKer.lean#L28-L63

import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD
import Definitions.hex_e9.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_FinQuot
import Definitions.hex_87.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_SingleSubMem
import Definitions.hex_39.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_TwMapEx
import Definitions.hex_2e.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_TwMapUniq
import Definitions.hex_8d.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_LevelJ
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_f3.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_LcOfKer
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Ws.H5 GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.H5.twJN :
    ∀ {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] {s : HidaSetting l L Ω} {V : s.Lev} {c : Coef l} {n : ℕ} {r : Resid V.frame c.O n} (B : UniversalOrdinaryDeterminantRing r) (J : Ideal B.B), B.Dense J → B.TwistOk J → ((l : ℕ) : B.B) ∈ maximalIdeal B.B → ∀ γ : V.frame.G₀ →* B.Bˣ, TwCh V.frame γ → ∀ τ : B.B →ₐ[c.O] B.B, TwMap B (RingHom.id B.B) (τ : B.B →+* B.B) γ → ∀ b ∈ J, ∀ N : ℕ, τ b ∈ J ⊔ maximalIdeal B.B ^ (N + 1) := by sorry
