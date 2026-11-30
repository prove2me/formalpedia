-- Prove2me | Theorems.hex_22.hex_1e.Thm_GlobalTheory_EnvCentre_center_directSum
-- name    : GlobalTheory.EnvCentre.center_directSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:39:16.184456+00:00
-- url     : https://prove2.me/theorems/221e0cf1-9e74-5204-a01c-b8d7ab755998
-- title:
--   Env Centre: center direct Sum
-- statement:
--   The Env Centre construction uses the center direct Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterEnvelopingAlgebraDirectSum.lean#L273-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterEnvelopingAlgebraDirectSum.lean#L273-L274

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterTensorProductMemRange
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutFinLit GlobalTheory.Published.AutFin
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (LieAt LieInf atPlace IsExpFam IsSmoothInf wordDer)
open scoped TensorProduct DirectSum Classical
open GlobalTheory GlobalTheory.EnvCentre
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem GlobalTheory.EnvCentre.center_directSum : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : ι → Type) [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℂ (L i)] (m : ∀ i, UniversalEnvelopingAlgebra ℂ (L i) →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (⨁ i, L i)), (∀ i x, m i (UniversalEnvelopingAlgebra.ι ℂ x) = UniversalEnvelopingAlgebra.ι ℂ (DirectSum.of L i x : ⨁ i, L i)) → Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (⨁ i, L i)) = Algebra.adjoin ℂ (⋃ i, m i '' (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (L i)) : Set _)) := by sorry
