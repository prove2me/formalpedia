-- Prove2me | Theorems.hex_21.hex_88.Thm_GlobalTheory_Mum_TensPolScal_exists_bilin
-- name    : GlobalTheory.Mum.TensPolScal.exists_bilin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:12:23.963517+00:00
-- url     : https://prove2.me/theorems/2188a613-2d2d-5e1c-94f9-9753059a7354
-- title:
--   Tens Pol Scal: exists bilin
-- statement:
--   The Tens Pol Scal construction uses the exists bilin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataScalarsMemMaximalIdealTendstoZero.lean#L25-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataScalarsMemMaximalIdealTendstoZero.lean#L25-L56

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_b7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiMemMaximalIdealTendstoZero
import Definitions.hex_3a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEvenCubicalValuesNotMemMaximalIdealPow
import Definitions.hex_a0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTensorPosDefFormPositive
import Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitValEqMul
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiInIffScalarMem
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_41.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnitsK
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataScalarsMemMaximalIdealTendstoZero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
open GlobalTheory.Mum.TensPos GlobalTheory.PsiScalUnit GlobalTheory.Mum.TensPol
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensPolScal

theorem GlobalTheory.Mum.TensPolScal.exists_bilin (R : Type) [CommRing R] (X : Type) [AddCommGroup X] [Module.Free ℤ X]
    (k : X → X → (FractionRing R)ˣ) (hs : ∀ a b, ∃ u ∈ unitsK R, k b a = u * k a b)
    (ha : ∀ a a' b, ∃ u ∈ unitsK R, k (a + a') b = u * (k a b * k a' b)) :
    ∃ B : X →ₗ[ℤ] X →ₗ[ℤ] Additive (FractionRing R)ˣ, ∀ a b, ∃ u ∈ unitsK R, k a b = u * (B a b).toMul := by sorry
