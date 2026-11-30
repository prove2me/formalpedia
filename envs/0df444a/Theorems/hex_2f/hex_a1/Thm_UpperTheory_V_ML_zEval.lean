-- Prove2me | Theorems.hex_2f.hex_a1.Thm_UpperTheory_V_ML_zEval
-- name    : UpperTheory.V.ML.zEval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:31:07.129777+00:00
-- url     : https://prove2.me/theorems/2fa1cc77-c5c6-571f-b7cc-c906bedb00fb
-- title:
--   ML: z Eval
-- statement:
--   The ML construction uses the z Eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/ZeNorm.lean#L163-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/ZeNorm.lean#L163-L287

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_28.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GenBUnits
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GalBasic
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_c8.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_GeneralizedBernoulliChangeLevel
import Definitions.hex_51.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Primeq
import Definitions.hex_79.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Condmap
import Definitions.hex_93.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BNzany
import Definitions.hex_e9.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_ZeNorm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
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

theorem UpperTheory.V.ML.zEval :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (c : HV.Coef l), l ≠ 2 → ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter c.O f) (e : ℕ), 1 ≤ e → ψ.IsPrimitive → ψ (-1) = (-1) ^ (e + 1) →
    (∃ g : G ℚ Ω, IsUnit ((((Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ g : c.Oˣ) : c.O) - (chiO ℚ Ω l c.O g : c.O))) →
    ∀ a : c.O, (a : PadicAlgCl l) = alN (e + 1) (ψ.ringHomComp c.O.val.toRingHom) → ∀ a₀ : c.O, a₀ ≠ 0 →
    ∃ (m b : ℕ) (_ : NeZero (ordCompl[l] f * l ^ m)) (σ : (ZMod (ordCompl[l] f * l ^ m))ˣ → G ℚ Ω), Dat l (ordCompl[l] f) m (ordCompl[l] f * l ^ m) (Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ ∧
      b < ordCompl[l] f * l ^ m ∧ (∀ t, Lifts (ordCompl[l] f * l ^ m) t (σ t)) ∧ a₀ * zVal (Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ σ b ∣ (l : c.O) ^ m ∧ zVal (Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ σ b ∣ a := by sorry
