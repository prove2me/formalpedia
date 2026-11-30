-- Prove2me | Theorems.hex_1f.hex_3a.Thm_UpperTheory_V_Ws_redDual
-- name    : UpperTheory.V.Ws.redDual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:42:35.438185+00:00
-- url     : https://prove2.me/theorems/1f3a056b-385f-5c35-bd2f-5b4f950936f5
-- title:
--   Ws: red Dual
-- statement:
--   The Ws construction uses the red Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedDual.lean#L76-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedDual.lean#L76-L148

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_0f.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.redDual :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (Φ : Fr O Γ) {k : Type} [Field k] (a : O →+* DualNumber k) (S : Finset (ℤ × ℤ)) (c : PD Φ.ι Γ k) (Q : PD Φ.ι Γ (DualNumber k)),
          (∀ x, (a x).snd = 0) → Φ.IsPair a Q → (∀ i j, IsLocallyConstant fun g => Q.r g i j) → (∀ g i j, (Q.r g i j).fst = c.r g i j) → (∀ v i j, (Q.n v i j).fst = c.n v i j) → Supp S Q.r →
          ((fun g => (Q.r g).map TrivSqZeroExt.snd * c.r g⁻¹, fun v => (Q.n v).map TrivSqZeroExt.snd * adj (c.n v)) : (Γ → M4 k) × (Φ.ι → M4 k)) ∈ Φ.Tan S c := by sorry
