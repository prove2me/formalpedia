-- Prove2me | Theorems.hex_20.hex_20.Thm_GlobalTheory_CompanionTheory_SphTheta_InertAsm_Wc_eq
-- name    : GlobalTheory.CompanionTheory.SphTheta.InertAsm.Wc_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:42.943634+00:00
-- url     : https://prove2.me/theorems/20203095-d14c-5dc8-97c6-c1c141b984a3
-- title:
--   Inert Asm: Wc eq
-- statement:
--   The Inert Asm construction uses the Wc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdEqZeroOfModulusEqOne.lean#L88-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdEqZeroOfModulusEqOne.lean#L88-L102

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Theorems.hex_3d.hex_21.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_algebraMap
import Theorems.hex_e1.hex_1d.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertAsm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)]
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep (modulus_norm modulus_algebraMap)

theorem GlobalTheory.CompanionTheory.SphTheta.InertAsm.Wc_eq {χ : AddChar F Circle} {σ : E ≃ₐ[F] E} {μ : Measure E} {c : Eˣ →* ℂˣ}
    (hc : IsUnramifiedChar c)
    (hform : ∀ (g : GL (Fin 2) F) (t : Eˣ), Algebra.norm F (t : E) = (g.val).det →
      GL2LocalData.rW χ σ μ 1 (g.val 0 0 / (g.val).det) (g.val 0 1) (g.val 1 0 / (g.val).det) (g.val 1 1)
        (fun x => intInd (x * (t : E))) 1 =
      (((modulus (mRow g) : ℝ)⁻¹ : ℝ) : ℂ) * GL2LocalData.nsg E (mRow g) * (χ (xRow g) : ℂ) *
        intInd ((t : E) * algebraMap F E (mRow g)⁻¹))
    (g : GL (Fin 2) F) (t : Eˣ) (ht : Algebra.norm F (t : E) = (g.val).det) :
    GL2LocalData.Wc χ σ μ 1 c intInd g = val χ c g t := by sorry
