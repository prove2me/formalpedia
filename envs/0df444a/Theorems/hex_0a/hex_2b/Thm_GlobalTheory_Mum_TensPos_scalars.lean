-- Prove2me | Theorems.hex_0a.hex_2b.Thm_GlobalTheory_Mum_TensPos_scalars
-- name    : GlobalTheory.Mum.TensPos.scalars
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:24:54.595241+00:00
-- url     : https://prove2.me/theorems/0a2bd8ee-9e2f-5710-9a08-a580ed8b9226
-- title:
--   Tens Pos: scalars
-- statement:
--   The Tens Pos construction uses the scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiMemMaximalIdealTendstoZero.lean#L96-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiMemMaximalIdealTendstoZero.lean#L96-L149

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_10.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEvenCubicalValuesNotMemMaximalIdealPowStatement
import Definitions.hex_01.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTensorPosDefFormPositiveStatement
import Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitValEqMul
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiInIffScalarMem
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_b7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiMemMaximalIdealTendstoZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensPos

theorem GlobalTheory.Mum.TensPos.scalars (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsLocalRing R]
    (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (a : X → (FractionRing R)ˣ)
    (hn : ∀ x, ∃ u ∈ unitsK R, a (-x) = u * a x)
    (hc : ∀ x y w, ∃ u ∈ unitsK R, a (x + y + w) * a x * a y * a w = u * (a (x + y) * a (x + w) * a (y + w)))
    (hp : ∀ x, x ≠ 0 → ∃ s ∈ maximalIdeal R, (a x : FractionRing R) = algebraMap R _ s)
    {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ) (hW : ((W + W.transpose).map (Int.cast : ℤ → ℝ)).PosDef)
    (a' : (Fin r → X) → (FractionRing R)ˣ)
    (h' : ∀ z, ∃ u ∈ unitsK R, a' z = u * ∏ i, ∏ j, (a (z i + z j) * (a (z i))⁻¹ * (a (z j))⁻¹) ^ W i j) :
    (∀ z, z ≠ 0 → ∃ s ∈ maximalIdeal R, (a' z : FractionRing R) = algebraMap R _ s) ∧
      ∀ n : ℕ, {z | ¬ ∃ s ∈ maximalIdeal R ^ n, (a' z : FractionRing R) = algebraMap R _ s}.Finite := by sorry
