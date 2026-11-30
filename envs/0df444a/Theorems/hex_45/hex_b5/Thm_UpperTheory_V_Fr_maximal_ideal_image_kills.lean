-- Prove2me | Theorems.hex_45.hex_b5.Thm_UpperTheory_V_Fr_maximal_ideal_image_kills
-- name    : UpperTheory.V.Fr.maximal_ideal_image_kills
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:30:26.46127+00:00
-- url     : https://prove2.me/theorems/45b5da11-a3a4-5fee-8452-0348321cec3f
-- title:
--   Fr: maximal ideal image kills
-- statement:
--   The Fr construction uses the maximal ideal image kills property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/MaximalIdealImageKills.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/MaximalIdealImageKills.lean#L7-L46

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_fd.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EqIdempotentCutOfComplementKills
import Definitions.hex_e5.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MemPowSmulLe
import Definitions.hex_61.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MaximalIdealImageKills
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.maximal_ideal_image_kills :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ S : Space O F n, ∀ {Q : Type} [CommRing Q] [IsLocalRing Q] [IsNoetherianRing Q] (f : ResidueField O →+* Q) (φ : S.A →+* Q), (∀ a : O, φ (algebraMap O S.A a) = f (residue O a)) → (∀ y ∈ S.mB, φ (S.inc y) ∈ maximalIdeal Q) → (S.u.map φ).triM = ⊥ → (S.u.map φ).IsBar f → ∀ y ∈ S.mB, φ (S.inc y) = 0 := by sorry
