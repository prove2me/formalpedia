-- Prove2me | solution 1 for PositivityTheory.PfBern.Assembly.eq_bot_or_eq_top_of_equiv_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:58:11.930896+00:00
-- url     : https://prove2.me/submissions/6161bf7c-aace-4e61-8b7d-c169c67371c4

import Mathlib
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Definitions.hex_30.hex_be.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_TwKerLeComapOf
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Assembly
variable {G : Type} [Group G] {X D A B Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup Z] [Module ℂ Z]
variable [TopologicalSpace G]
omit [TopologicalSpace G]
namespace PositivityTheory.PfBern.Assembly
theorem _root_.solution {σ : Representation ℂ G D} {τ : Representation ℂ G Z} {χ : G →* ℂˣ}
    (e : σ.Equiv (twist τ χ)) (hτ : τ.IsIrreducible) (I : Submodule ℂ D) (hI : ∀ g, ∀ y ∈ I, σ g y ∈ I) :
    I = ⊥ ∨ I = ⊤ := by
  let f : D →ₗ[ℂ] Z := e.toLinearEquiv.toLinearMap
  have key : ∀ g y, f (σ g y) = twist τ χ g (f y) :=
    fun g y => LinearMap.congr_fun (e.isIntertwining' g) y
  have hinv : ∀ g, ∀ z ∈ I.map f, τ g z ∈ I.map f := by
    intro g z hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
    have h2 : τ g (f y) = (((χ g)⁻¹ : ℂˣ) : ℂ) • twist τ χ g (f y) := by
      rw [twist_apply, smul_smul, Units.inv_mul, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.mem_map.2 ⟨σ g y, hI g y hy, key g y⟩)
  let S : Subrepresentation τ := ⟨I.map f, fun g v hv => hinv g v hv⟩
  have hinjf : Function.Injective (Submodule.map f) :=
    Submodule.map_injective_of_injective e.toLinearEquiv.injective
  rcases hτ.eq_bot_or_eq_top S with hS | hS
  · left
    apply hinjf
    rw [Submodule.map_bot]
    exact congrArg Subrepresentation.toSubmodule hS
  · right
    apply hinjf
    rw [Submodule.map_top, LinearMap.range_eq_top.2 e.toLinearEquiv.surjective]
    exact congrArg Subrepresentation.toSubmodule hS
end PositivityTheory.PfBern.Assembly
