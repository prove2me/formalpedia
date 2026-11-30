-- Prove2me | Theorems.hex_33.hex_04.Thm_GlobalTheory_ResOrth_exists_residue_embedding
-- name    : GlobalTheory.ResOrth.exists_residue_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:38:54.23383+00:00
-- url     : https://prove2.me/theorems/330490c1-8a03-583a-8805-e7cbbbb2ec0e
-- title:
--   Res Orth: exists residue embedding
-- statement:
--   The Res Orth construction uses the exists residue embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBlochKatoLatticeDualOrthogonal.lean#L94-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBlochKatoLatticeDualOrthogonal.lean#L94-L116

import Mathlib
import Definitions.hex_53.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlochKatoCocycleIffOrthogonalLatticeStatement
import Definitions.hex_5b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CobOfGen
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_2b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBlochKatoLatticeDualOrthogonal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.ResOrth
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.ResOrth.exists_residue_embedding {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ f : IsLocalRing.ResidueField O →ₗ[O] KmodO O, Function.Injective f ∧ ∀ a : O,
      f (IsLocalRing.residue O a) =
        Submodule.Quotient.mk ((algebraMap O (FractionRing O) ϖ)⁻¹ * algebraMap O (FractionRing O) a) := by sorry
