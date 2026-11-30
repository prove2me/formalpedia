-- Prove2me | Theorems.hex_2a.hex_f4.Thm_UpperTheory_V_ML_kolStep
-- name    : UpperTheory.V.ML.kolStep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:02:17.480124+00:00
-- url     : https://prove2.me/theorems/2af4d730-111f-5f4d-9cb6-82e83ac90215
-- title:
--   ML: kol Step
-- statement:
--   The ML construction uses the kol Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/KolStep.lean#L135-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/KolStep.lean#L135-L259

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_00.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_KolHom
import Definitions.hex_1b.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_DerBasic
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GalBasic
import Definitions.hex_d7.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_AdmProd
import Definitions.hex_a3.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_KolStep
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem UpperTheory.V.ML.kolStep :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l M F r a : ℕ) [NeZero M], F ≠ 0 → M ∣ F → r.Prime → ∀ (ζ : Ω), IsPrimitiveRoot ζ M → ∀ δ : G ℚ Ω, Pows M a δ →
    ∀ (x : ℕ → Ω) (s : ℕ → ℕ → ℕ), Sys l F r x s → ∀ (τ : ℕ → G ℚ Ω) (q : ℕ) (L : List ℕ), AdmL l F r (q :: L) → (∀ p ∈ q :: L, IsTau p (τ p)) →
    ∀ κ κ' : G ℚ Ω → ZMod M, IsKol M F L.prod ζ δ a (der τ L (x L.prod)) κ → IsKol M F (q :: L).prod ζ δ a (der τ (q :: L) (x (q :: L).prod)) κ' →
    ∀ A : ValuationSubring Ω, Over A q → ∀ t ∈ Ine (F := ℚ) A, (∀ w : Ω, w ^ q = 1 → t w = τ q w) → ∀ φ : G ℚ Ω, IsFrob (F := ℚ) A q φ →
    κ' t = -((s L.prod q : ZMod M) * κ φ) := by sorry
