-- Prove2me | Theorems.hex_33.hex_4d.Thm_UpperTheory_V_UnitaryThreeInertia_isPtHom_sign
-- name    : UpperTheory.V.UnitaryThreeInertia.isPtHom_sign
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:35:28.308809+00:00
-- url     : https://prove2.me/theorems/334dba20-9376-4733-8d79-39d7883e98ca
-- title:
--   Unitary Three Inertia: is Pt Hom sign
-- statement:
--   The Unitary Three Inertia construction uses the is Pt Hom sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/PtSign.lean#L104-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/PtSign.lean#L104-L140

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_2d.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresEx
import Definitions.hex_b6.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_PtSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.isPtHom_sign :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    ∀ (g₁ : Γ), F.Marked g₁ → ∀ {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (u : Γ →* GG 3 R), F.IsUniv g₁ u →
    ∀ {K : Type} [CommRing K] [Algebra O K] (ξ : Sring O u →ₐ[O] K) (r : Γ →* GG 3 K), IsPtHom u ξ r →
      (Upper F.η r ↔ ∀ j < 0, ∀ x (hx : x ∈ wpart O u j), ξ ⟨x, mem_Sring u hx⟩ = 0) ∧ (Lower F.η r ↔ ∀ j > 0, ∀ x (hx : x ∈ wpart O u j), ξ ⟨x, mem_Sring u hx⟩ = 0) := by sorry
