-- Prove2me | Theorems.hex_2c.hex_6c.Thm_UpperTheory_gLift_toLift_inH_and_surjective
-- name    : UpperTheory.gLift_toLift_inH_and_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:34.514853+00:00
-- url     : https://prove2.me/theorems/2c6c5a87-7254-5085-bda4-6e14badf5f66
-- title:
--   Upper Theory: g Lift to Lift in H and surjective
-- statement:
--   The Upper Theory construction uses the g Lift to Lift in H and surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/GLiftToLiftInHAndSurjective.lean#L44-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/GLiftToLiftInHAndSurjective.lean#L44-L113

import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GLiftToLiftInHAndSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg

theorem UpperTheory.gLift_toLift_inH_and_surjective :
    ∀ {O : Type} [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ] {η : Γ →* ℤˣ} {Ψ : Γ →* Oˣ} (hη : IsLocallyConstant η)
          {R : Type} [CommRing R] [Algebra O R] [IsCO O R],
          (∀ r : GLift O η Ψ R, (form6 O).InH (emb.comp (r0 η Ψ)) R (r.toLift hη)) ∧
          ∀ r' : Lift O (emb.comp (rbar O η Ψ)) R, (form6 O).InH (emb.comp (r0 η Ψ)) R r' → ∃ r : GLift O η Ψ R, r.toLift hη = r' := by sorry
