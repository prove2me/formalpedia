-- Prove2me | Theorems.hex_25.hex_15.Thm_UpperTheory_V_Ws_H5_levelJ
-- name    : UpperTheory.V.Ws.H5.levelJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:07.980287+00:00
-- url     : https://prove2.me/theorems/25153f77-75ef-533e-a1fc-731157a0e23f
-- title:
--   H5: level J
-- statement:
--   The H5 construction uses the level J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/LevelJ.lean#L16-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/LevelJ.lean#L16-L78

import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD
import Definitions.hex_1d.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistOf
import Definitions.hex_d0.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_Fourier
import Definitions.hex_8d.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_LevelJ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_f1.hex_34.Thm_UpperTheory_V_Ws_H5_TwMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Ws.H5 GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.H5.levelJ :
    ∀ {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] {s : HidaSetting l L Ω} {V : s.Lev} {c : Coef l} {n : ℕ} {r : Resid V.frame c.O n} (B : UniversalOrdinaryDeterminantRing r) (J : Ideal B.B), B.Dense J → B.TwistOk J → ∀ (Q : Type) [CommGroup Q] [Finite Q], IsPGroup l Q → ∀ q : V.frame.G₀ →* Q, IsOpen (q.ker : Set V.frame.G₀) → Anti V.frame q → ∀ tw : B.B →ₐ[c.O] MonoidAlgebra B.B Q, TwMap B (algebraMap B.B (MonoidAlgebra B.B Q)) (tw : B.B →+* MonoidAlgebra B.B Q) ((MonoidAlgebra.of B.B Q).toHomUnits.comp q) → ∀ b ∈ J, ∀ z : Q, (tw b).coeff z ∈ J := by sorry
