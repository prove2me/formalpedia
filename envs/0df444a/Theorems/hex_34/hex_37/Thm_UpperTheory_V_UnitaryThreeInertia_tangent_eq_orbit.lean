-- Prove2me | Theorems.hex_34.hex_37.Thm_UpperTheory_V_UnitaryThreeInertia_tangent_eq_orbit
-- name    : UpperTheory.V.UnitaryThreeInertia.tangent_eq_orbit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:44:03.010684+00:00
-- url     : https://prove2.me/theorems/3437d909-f79a-4b13-83c5-41f0dbd44a41
-- title:
--   Unitary Three Inertia: tangent eq orbit
-- statement:
--   The Unitary Three Inertia construction uses the tangent eq orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ContinuousCompOfFilteredContinuity.lean#L262-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ContinuousCompOfFilteredContinuity.lean#L262-L399

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_2a.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsUniqueIsPtHom
import Definitions.hex_b6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_UnivGr
import Definitions.hex_6a.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_Adjoin
import Definitions.hex_88.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NormCob
import Definitions.hex_11.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCoc
import Definitions.hex_6e.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ZetaReducibleRepEqSubInvAndIsUnit
import Definitions.hex_76.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrInternal
import Definitions.hex_1c.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ContinuousCompOfFilteredContinuity
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.tangent_eq_orbit :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] [FaithfulSMul O (PadicAlgCl l)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    ∀ (g₁ : Γ), F.Marked g₁ → ∀ {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (u : Γ →* GG 3 R), F.IsUniv g₁ u →
    Module.Finite O (wpart O u 0) → ∀ (ξ : Sring O u →ₐ[O] (PadicAlgCl l)) (r : Γ →* GG 3 (PadicAlgCl l)), IsPtHom u ξ r → F.Rigid r → ∀ D ∈ PtDer ξ (PadicAlgCl l), ∃ a : (PadicAlgCl l), ∀ (j : ℤ) x (hx : x ∈ wpart O u j), D ⟨x, mem_Sring u hx⟩ = a * j * ξ ⟨x, mem_Sring u hx⟩ := by sorry
