-- Prove2me | Theorems.hex_1f.hex_57.Thm_GlobalTheory_AutQuot_Model_isIrreducible_of_linearEquiv
-- name    : GlobalTheory.AutQuot.Model.isIrreducible_of_linearEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:59:41.014427+00:00
-- url     : https://prove2.me/theorems/1f570153-c74f-5b96-bf98-ccf19d13b7f7
-- title:
--   Model: is Irreducible of linear Equiv
-- statement:
--   The Model construction uses the is Irreducible of linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoordinateModelOfAlgWeight.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoordinateModelOfAlgWeight.lean#L11-L29

import Mathlib
import Definitions.hex_da.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfOfNodupAlg
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordinateModelOfAlgWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AutQuot GlobalTheory.AutQuot.Model

theorem GlobalTheory.AutQuot.Model.isIrreducible_of_linearEquiv {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {ρ : Representation F G V} {σ : Representation F G W} (κ : V ≃ₗ[F] W)
    (h : ∀ g v, κ (ρ g v) = σ g (κ v)) (hρ : ρ.IsIrreducible) : σ.IsIrreducible := by sorry
