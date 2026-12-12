-- Prove2me | Theorems.hex_39.hex_fa.Thm_GlobalTheory_Mum_TensPos_mem_of_unit
-- name    : GlobalTheory.Mum.TensPos.mem_of_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:55:09.469481+00:00
-- url     : https://prove2.me/theorems/39fa0c70-f113-5b37-b4c3-7169cf172324
-- title:
--   Tens Pos: mem of unit
-- statement:
--   The Tens Pos construction uses the mem of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiMemMaximalIdealTendstoZero.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiMemMaximalIdealTendstoZero.lean#L90-L94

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

theorem GlobalTheory.Mum.TensPos.mem_of_unit {R : Type} [CommRing R] (I : Ideal R) {u x : (FractionRing R)ˣ} (hu : u ∈ unitsK R)
    (hx : ∃ s ∈ I, (x : FractionRing R) = algebraMap R _ s) : ∃ s ∈ I, ((u * x : (FractionRing R)ˣ) : FractionRing R) = algebraMap R _ s := by sorry
