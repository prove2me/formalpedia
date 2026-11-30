-- Prove2me | Theorems.hex_10.hex_fd.Thm_UpperTheory_V_ML_xJac
-- name    : UpperTheory.V.ML.xJac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:34:31.032186+00:00
-- url     : https://prove2.me/theorems/10fd6778-ce48-4e0c-93cc-bb6aea7b6e59
-- title:
--   ML: x Jac
-- statement:
--   The ML construction uses the x Jac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/XJacPowNe.lean#L130-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/XJacPowNe.lean#L130-L184

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_1b.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_FfsumPow
import Definitions.hex_b4.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_RedRoot
import Definitions.hex_53.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_JacDvd
import Definitions.hex_38.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_Sqfree
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_SplitProd
import Definitions.hex_ee.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_XJacPowNe
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise

theorem UpperTheory.V.ML.xJac :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (b p : ℕ) [Fact p.Prime] (π : 𝓞 K →+* ZMod p) (χ : MulChar (ZMod p) (𝓞 K)), p.Coprime M → b < M →
    (∀ x : ZMod p, x ≠ 0 → χ x ^ M = 1 ∧ π (χ x) = x ^ ((p - 1) / M)) →
    IsX M K b (RingHom.ker π) (sg M K (-1) ((∏ j ∈ Finset.Ico 1 b, jacobiSum χ (χ ^ j) : 𝓞 K) : K) / ((∏ j ∈ Finset.Ico 1 b, jacobiSum χ (χ ^ j) : 𝓞 K) : K)) := by sorry
