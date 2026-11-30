-- Prove2me | Theorems.hex_2b.hex_40.Thm_UpperTheory_V_Fr_ep_gbox
-- name    : UpperTheory.V.Fr.ep_gbox
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:29:53.7618+00:00
-- url     : https://prove2.me/theorems/2b403cb3-f9f2-5887-9f7f-51b4a8a2639e
-- title:
--   Fr: ep gbox
-- statement:
--   The Fr construction uses the ep gbox property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EpGbox.lean#L41-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EpGbox.lean#L41-L78

import Definitions.hex_57.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpresGr
import Definitions.hex_b5.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpGflag
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpGbox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.ep_gbox :
    ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] {F : Frame l k} (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O], IsUnit (2 : O) → F.del F.c = -1 → ∀ (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (σ : R →ₐ[O] R), (∀ y, σ (σ y) = y) → ∀ (ρ : NRep F 3 R) (B₀ : Box F 3 R), B₀.Of ρ → (ρ.bar O).Good → (∀ g a b, ρ.r g a b ∈ evp σ (pw a b)) → (∀ v i s, (ρ.ψ v i s : R) ∈ evp σ 0) → ∃ (B : Box F 3 R) (π : F.V → Fin 3 → ZMod 2), B.Of ρ ∧ B.r = B₀.r ∧ B.Gr σ π := by sorry
