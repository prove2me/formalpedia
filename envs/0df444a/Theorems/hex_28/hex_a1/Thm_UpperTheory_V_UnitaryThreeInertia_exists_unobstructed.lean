-- Prove2me | Theorems.hex_28.hex_a1.Thm_UpperTheory_V_UnitaryThreeInertia_exists_unobstructed
-- name    : UpperTheory.V.UnitaryThreeInertia.exists_unobstructed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:38:34.541246+00:00
-- url     : https://prove2.me/theorems/28a1ee66-c952-5813-bf46-c66275be69e9
-- title:
--   Unitary Three Inertia: exists unobstructed
-- statement:
--   The Unitary Three Inertia construction uses the exists unobstructed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsUnobstructed.lean#L14-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsUnobstructed.lean#L14-L127

import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
import Definitions.hex_45.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsGradedLiftUnitaryLocalTame
import Definitions.hex_39.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsLiftD
import Definitions.hex_19.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsLiftU
import Definitions.hex_2b.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSmallExtensionFactorizationOfFunctional
import Definitions.hex_f9.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LiftAlongSurjectionGraded
import Definitions.hex_3f.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CardDualResidueFieldEqCardOfMaximalIdealSmulEqZe
import Definitions.hex_65.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GradedMatrixMulInv
import Definitions.hex_03.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtPushOfLocAt
import Definitions.hex_92.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsUnobstructed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory.V.UnitaryThreeInertia.Obs

theorem UpperTheory.V.UnitaryThreeInertia.exists_unobstructed :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    F.LocVan → ∀ g₁, F.Marked g₁ → ∀ {R R' : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing R'] [Algebra O R'] [IsCO O R'] (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜] (p : R →ₐ[O] R') (j : ℤ), Function.Surjective p → SmallExt O 𝒜 (RingHom.ker p) j →
    Module.Finite (ResidueField O) (F.Ob j) → Nat.card (ResidueField O) ^ Module.finrank (ResidueField O) (F.Ob j) < Nat.card (RingHom.ker p) →
      ∀ (r' : Γ →* GG 3 R'), F.IsPt g₁ r' → (∀ g, ∃ X, GrMat 𝒜 X ∧ X.map p = (r' g).mat) →
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra O R'') (_ : IsCO O R'') (p₁ : R →ₐ[O] R'') (q : R'' →ₐ[O] R') (r : Γ →* GG 3 R''),
        Function.Surjective p₁ ∧ q.comp p₁ = p ∧ ¬ Function.Injective q ∧ F.IsPt g₁ r ∧ push q r = r' := by sorry
