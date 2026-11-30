-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffglAssembly.genFin_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:49:49.244932+00:00
-- url     : https://prove2.me/submissions/d6912e1c-e5f7-4422-a1a7-0b6e25651631

import Mathlib
import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Theorems.hex_2f.hex_bc.Thm_GlobalTheory_CompanionTheory_AffglAssembly_isCuspidal_of_constantTerm
import Theorems.hex_74.hex_e4.Thm_GroundTheory_Automorphic_AutomorphicForm_isAddFundamentalDomain_unipFundamentalDomain
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl Topology Matrix GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffglAssembly
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.AffglAssembly
theorem _root_.solution (hC : CuspFin E a) (hT : ∀ r, 0 < r → r < a → CTFin E a r) : GenFin E a := by
  intro L hL W _ _ _ ρ hρ J hJ
  let R := {r : ℕ // 0 < r ∧ r < a}
  have : Finite R := Finite.of_injective (fun r : R => (⟨r.1, r.2.2⟩ : Fin a))
    fun x y h => Subtype.ext (congrArg (fun z : Fin a => z.1) h)
  have ct := fun r : R => hT r.1 r.2.1 r.2.2 L hL W ρ hρ J hJ
  choose V hVf hV using ct
  have : ∀ r, FiniteDimensional ℂ (V r) := hVf
  have hm : ∀ (r : R) (ψ : genSub L ρ J), ctMap L ρ J r.1 ψ ∈ V r := fun r ψ =>
    hV r ψ.1 ψ.2 (AutomorphicForm.unipMeasure E a r.1) (AutomorphicForm.unipFundamentalDomain E a r.1)
      inferInstance AutomorphicForm.isAddFundamentalDomain_unipFundamentalDomain
  let Φ : genSub L ρ J →ₗ[ℂ] (∀ r : R, V r) :=
    LinearMap.pi fun r => (ctMap L ρ J r.1).codRestrict (V r) (hm r)
  have hker : FiniteDimensional ℂ (LinearMap.ker Φ) := by
    have hC' := hC L hL W ρ hρ J hJ
    have hle : (LinearMap.ker Φ).map (genSub L ρ J).subtype ≤
        Submodule.span ℂ {φ | φ ∈ genSpace L ρ J ∧ IsCuspidal φ.1} := by
      rintro _ ⟨ψ, hψ, rfl⟩
      refine Submodule.subset_span ⟨ψ.2, isCuspidal_of_constantTerm ψ.2.1.left fun r h0 h1 g => ?_⟩
      exact congrFun (congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 hψ) ⟨r, h0, h1⟩)) g
    have : FiniteDimensional ℂ ((LinearMap.ker Φ).map (genSub L ρ J).subtype) :=
      Submodule.finiteDimensional_of_le hle
    exact Module.Finite.equiv
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) (LinearMap.ker Φ)).symm
  have hfin : FiniteDimensional ℂ (genSub L ρ J) := by
    have : Module.Finite ℂ (genSub L ρ J ⧸ LinearMap.ker Φ) := Module.Finite.equiv Φ.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker Φ)
  rw [show Submodule.span ℂ (genSpace L ρ J) = genSub L ρ J from Submodule.span_eq (genSub L ρ J)]
  exact hfin
end GlobalTheory.CompanionTheory.AffglAssembly
