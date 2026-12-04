-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdjQuot.nonempty_multiProd_fin_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:56:51.546303+00:00
-- url     : https://prove2.me/submissions/4f1cc3d5-e63e-4a5b-8074-4c9aa6edf69b

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_12.hex_15.Thm_GlobalTheory_LocGL_nonempty_equiv_multiProd_one
import Theorems.hex_ec.hex_96.Thm_GlobalTheory_ProdReorder_eqv_symm
import Theorems.hex_67.hex_5d.Thm_GlobalTheory_ProdReorder_eqv_trans
import Theorems.hex_04.hex_a2.Thm_GlobalTheory_ProdReorder_multiProd_placing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.ProdReorder
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjQuot
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {r t N : ℕ}
namespace GlobalTheory.CompanionTheory.AdjQuot
theorem _root_.solution {d : Fin 1 → ℕ} {X : Fin 1 → Type} [iX : ∀ a, AddCommGroup (X a)]
    [mX : ∀ a, Module ℂ (X a)] (π : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)) (hs : IsSmooth (π 0))
    (e : (Σ a, Fin (d a)) ≃ Fin (d 0)) : Nonempty ((multiProd e π).Equiv (π 0)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = fun _ => n := ⟨d 0, funext fun a => by rw [Subsingleton.elim a 0]⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, X = fun _ => Y := ⟨X 0, funext fun a => by rw [Subsingleton.elim a 0]⟩
  obtain ⟨i, rfl⟩ : ∃ i, iX = fun _ => i := ⟨iX 0, funext fun a => by rw [Subsingleton.elim a 0]⟩
  obtain ⟨j, rfl⟩ : ∃ j, mX = fun _ => j := ⟨mX 0, funext fun a => by rw [Subsingleton.elim a 0]⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, π = fun _ => ρ := ⟨π 0, funext fun a => by rw [Subsingleton.elim a 0]⟩
  let f : (Σ _ : Fin 1, Fin n) ≃ Fin n :=
    { toFun := Sigma.snd
      invFun := fun i => ⟨0, i⟩
      left_inv := fun ⟨a, i⟩ => by obtain rfl := Subsingleton.elim a 0; rfl
      right_inv := fun _ => rfl }
  exact eqv_trans (multiProd_placing e f _) (eqv_symm (nonempty_equiv_multiProd_one hs f fun _ _ => rfl))
end GlobalTheory.CompanionTheory.AdjQuot
