-- Prove2me | Theorems.hex_2e.hex_74.Thm_UpperTheory_V_U3_model_lower
-- name    : UpperTheory.V.U3.model_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:29:03.623138+00:00
-- url     : https://prove2.me/theorems/2e74e163-e614-567b-9732-06a90de91849
-- title:
--   U3: model lower
-- statement:
--   The U3 construction uses the model lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ModelLower.lean#L373-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ModelLower.lean#L373-L401

import Definitions.hex_95.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
import Definitions.hex_0a.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_EntInMulRight
import Definitions.hex_f0.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefNorm
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCob
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_31.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSqz
import Definitions.hex_f0.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelLower
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV

theorem UpperTheory.V.U3.model_lower :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] {K : Type} [NormedField K] [Algebra O K] {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      {η : Γ →* ℤˣ} {Ψ : Γ →* (O)ˣ} {N : Set Γ} {ι : H →* Γ} {hι : Continuous ι}
      {U : Univ (GCond.noCondition O (η.comp ι) (Ψ.comp ι))} {I : Ideal U.R} {cc g₁ : Γ} (S : SRing N hι U I cc g₁) (M : Model S K), IsUnit (2 : O) → Marks η Ψ cc g₁ →
      LemmaM' → LocGood U I → (∀ j : ℤ, AdicCont (maximalIdeal O) fun g => ((Ψ g ^ j : Oˣ) : O)) → (∀ g ∈ N, r0 η Ψ g = 1) →
      ∀ a : O, a ≠ 0 → ∀ (MM : Type) [AddCommGroup MM] [Module O MM]
        (γ : MM →+ (Γ → Matrix (Fin 3) (Fin 3) (O ⧸ Ideal.span {a}))), Function.Injective γ → (∀ x, γ x ∈ shaCoc η Ψ N ι cc g₁ a) →
        Module.length O MM ≤ M.len := by sorry
