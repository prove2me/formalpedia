-- Prove2me | Theorems.hex_2d.hex_66.Thm_UpperTheory_V_Fr_frame_fiber_eq
-- name    : UpperTheory.V.Fr.frame_fiber_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:29:46.095138+00:00
-- url     : https://prove2.me/theorems/2d667eb5-5f1e-58bd-aae3-982a812994c7
-- title:
--   Fr: frame fiber eq
-- statement:
--   The Fr construction uses the frame fiber eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FrameFiberEq.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FrameFiberEq.lean#L6-L42

import Definitions.hex_25.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrYMap
import Definitions.hex_e5.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MemPowSmulLe
import Definitions.hex_95.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrameFiberEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.frame_fiber_eq :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ (S : Space O F n) (I : Ideal S.A), S.x0 ≤ I → ∃ f : ResidueField O →+* S.A ⧸ I, (S.u.map (Ideal.Quotient.mk I)).IsBar f ∧ (∀ i j, IsLocallyConstant fun g => (S.u.map (Ideal.Quotient.mk I)).r g i j) ∧ Subring.closure (Set.range f ∪ {x | ∃ g i j, x = (S.u.map (Ideal.Quotient.mk I)).r g i j}) = ⊤ := by sorry
