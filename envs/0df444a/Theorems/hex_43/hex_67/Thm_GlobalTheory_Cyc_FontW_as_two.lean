-- Prove2me | Theorems.hex_43.hex_67.Thm_GlobalTheory_Cyc_FontW_as_two
-- name    : GlobalTheory.Cyc.FontW.as_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:41:09.400575+00:00
-- url     : https://prove2.me/theorems/4367e16e-aa06-53a1-8a1c-173c27c9707c
-- title:
--   Font W: as two
-- statement:
--   The Font W construction uses the as two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeNhds.lean#L76-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeNhds.lean#L76-L95

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FontW
variable {Z O W P : Type*} [CommRing Z] [CommRing O] [CommRing W] [Algebra Z O] [Algebra Z W]
  [AddCommGroup P] [Module O P]

theorem GlobalTheory.Cyc.FontW.as_two [Module.Flat Z O] [Module.Flat O P] (f : W →ₐ[Z] W) (h1 : ∀ y, ∃ b, f b - b = y)
    (h2 : ∀ b, f b = b → ∃ z, b = algebraMap Z W z) :
    (∀ y, ∃ b, TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id O O) f).toLinearMap
      (LinearMap.id : P →ₗ[O] P) b - b = y) ∧
    ∀ b, TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id O O) f).toLinearMap
      (LinearMap.id : P →ₗ[O] P) b = b → ∃ t : P, b = (1 : O ⊗[Z] W) ⊗ₜ[O] t := by sorry
