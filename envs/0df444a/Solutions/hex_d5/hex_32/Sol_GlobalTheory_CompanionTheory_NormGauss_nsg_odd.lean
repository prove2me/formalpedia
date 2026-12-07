-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormGauss.nsg_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:22.456073+00:00
-- url     : https://prove2.me/submissions/7d82dab0-b3b7-4179-842d-191e2b50219d

import Mathlib
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Theorems.hex_f0.hex_9c.Thm_GlobalTheory_CompanionTheory_NormGauss_ord_normE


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep Ad3.K.GL2LocalData
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [hE : Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.NormGauss
theorem _root_.solution (h1 : ord (algebraMap F E (unifUnit F : F)) = 1) {δ : F} (ho : ord δ = -1) : nsg E δ = -1 := by
  unfold nsg
  rw [if_neg]
  rintro ⟨t, ht⟩
  have := ord_normE hE.out h1 (t : E)
  rw [ht, ho] at this
  omega
end GlobalTheory.CompanionTheory.NormGauss
