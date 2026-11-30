-- Prove2me | Theorems.hex_1b.hex_87.Thm_P2M_GlobalTheory_EnvCentre_algHom_ext___f8dc52a42842
-- name    : P2M_GlobalTheory_EnvCentre_algHom_ext___f8dc52a42842
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:38:54.327143+00:00
-- url     : https://prove2.me/theorems/1b87c7a4-3d6f-5cbd-9d1b-0ca1c476d57c
-- title:
--   P2 M Global Theory Env Centre alg Hom ext   f8dc52a42842: P2 M Global Theory Env Centre alg Hom ext   f8dc52a42842
-- statement:
--   The P2 M Global Theory Env Centre alg Hom ext   f8dc52a42842 construction uses the P2 M Global Theory Env Centre alg Hom ext   f8dc52a42842 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterEnvelopingAlgebraDirectSum.lean#L212-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterEnvelopingAlgebraDirectSum.lean#L212-L214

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

theorem P2M_GlobalTheory_EnvCentre_algHom_ext___f8dc52a42842 {L C : Type} [LieRing L] [LieAlgebra ℂ L] [Ring C] [Algebra ℂ C]
    {f g : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] C} (h : ∀ x, f (ι ℂ x) = g (ι ℂ x)) : f = g := by sorry

alias «GlobalTheory».«EnvCentre».«algHom_ext_ι» := P2M_GlobalTheory_EnvCentre_algHom_ext___f8dc52a42842
