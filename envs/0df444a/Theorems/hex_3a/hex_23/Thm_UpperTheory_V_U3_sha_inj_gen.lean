-- Prove2me | Theorems.hex_3a.hex_23.Thm_UpperTheory_V_U3_sha_inj_gen
-- name    : UpperTheory.V.U3.sha_inj_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:01:56.590461+00:00
-- url     : https://prove2.me/theorems/3a23599e-278b-5ed0-b76d-b74d9730795c
-- title:
--   U3: sha inj gen
-- statement:
--   The U3 construction uses the sha inj gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ShaInjGen.lean#L338-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ShaInjGen.lean#L338-L361

import Definitions.hex_55.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ConjStable
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_69.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_QocEquiv
import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_11.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ShaInjGen
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Matrix
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.U3
set_option maxHeartbeats 1000000

theorem UpperTheory.V.U3.sha_inj_gen {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] {H : Type} [Group H]
    [TopologicalSpace H] (e n : ℕ) (θ : G ℚ Ω →* Oˣ) (η : G ℚ Ω →* ℤˣ) (N : Set (G ℚ Ω)) (ι : H →* G ℚ Ω)
    (c g₁ : G ℚ Ω) (b : O) (hb : b ≠ 0) (hM : Marks η (Chr.Psi l e θ) c g₁) (h2 : IsUnit (2 : O))
    (hK0 : ∀ g ∈ N, r0 η (Chr.Psi l e θ) g = 1) (hK : ∀ g ∈ N, ∃ D ∈ shaFam ℚ Ω n, g ∈ D)
    (hD : ι.range ∈ shaFam ℚ Ω n) (s' : H) (hsu : IsUnit ((Chr.Psi l e θ (ι s') : O) ^ 2 - 1)) :
    ∃ γ : Submodule.torsionBy O (ShaU (Chr.rho l e θ) n ⊤) b →+
        (G ℚ Ω → Matrix (Fin 3) (Fin 3) (O ⧸ Ideal.span {b})),
      Function.Injective γ ∧ ∀ x, γ x ∈ shaCoc η (Chr.Psi l e θ) N ι c g₁ b := by sorry
