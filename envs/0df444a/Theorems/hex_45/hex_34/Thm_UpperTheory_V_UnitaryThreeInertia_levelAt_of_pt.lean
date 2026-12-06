-- Prove2me | Theorems.hex_45.hex_34.Thm_UpperTheory_V_UnitaryThreeInertia_levelAt_of_pt
-- name    : UpperTheory.V.UnitaryThreeInertia.levelAt_of_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:47:09.98615+00:00
-- url     : https://prove2.me/theorems/4534e4e5-ad04-54d3-b4d5-6e7bc9b34424
-- title:
--   Unitary Three Inertia: level At of pt
-- statement:
--   The Unitary Three Inertia construction uses the level At of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LevelAt.lean#L172-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LevelAt.lean#L172-L271

import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_ef.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DyadicCharacterPowerNeOne
import Definitions.hex_8d.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GaussianFieldRangeEqKerQuarticChar
import Definitions.hex_ee.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbFam
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_5b.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalMultiplication
import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LevelAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia
open UpperTheory.V.Base

theorem UpperTheory.V.UnitaryThreeInertia.levelAt_of_pt :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] (c : Coef l) {N : ℕ} [NeZero N] (e : ℕ) (ψ : DirichletCharacter c.O N) (o₁ : ℕ), HostData l e ψ o₁ →
    ∀ (S : Finset Pl) (A : S → ValuationSubring Ω) (F : Frame c.O (Formalism.ConjugateSelfDual.G ℚ Ω) (Gam Ω S) S), IsHostFrame Ω c e ψ S A F →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra K Ω] [IsScalarTower ℚ K Ω], IsQi K → ∀ (g₁ : Gam Ω S), F.Marked g₁ → ∀ r : Gam Ω S →* GG 3 (PadicAlgCl l), F.IsCharZeroPt g₁ r → ∀ ρ : G K Ω →* GL (Fin 3) (Qbar l), (∀ s : G K Ω, (ρ s : Matrix (Fin 3) (Fin 3) (Qbar l)) = (r (toGS Ω _ (s.restrictScalars ℚ))).mat) → Af.LevelAt l N ![(e : ℤ), 0, -(e : ℤ)] ρ := by sorry
