-- Prove2me | solution 1 for GlobalTheory.OneForm.imageLe_of_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:29:17.13236+00:00
-- url     : https://prove2.me/submissions/023164b7-0ebd-432d-b3c9-80b8efe3e165

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_60.hex_6c.Thm_GlobalTheory_OneForm_image_le_of_type
import Theorems.hex_e7.hex_72.Thm_GlobalTheory_OneForm_range_toF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m}
namespace GlobalTheory.OneForm
theorem _root_.solution (hX : ∀ χ ∈ A.X, IsAbsIrrChar χ) (X : CxData A.fam.amb) (ρ : Representation ℂ G X.EE)
    (heq : ThetaEquivariant X ρ) (P : Subgroup G) (ψ : P →* Kˣ) (hgen : ∀ χ ∈ A.X, typeSum P ψ χ ≠ 0)
    (h : ImageLe X P ψ) (P' : Subgroup G) (ψ' : P' →* Kˣ) : ImageLe X P' ψ' := by
  obtain ⟨ρF, hj, hΘ, hup⟩ := heq
  have hZ : ∀ t g, ∀ x ∈ X.Z t, A.leftGroupActionRight t g x ∈ X.Z t := by
    rintro t g x ⟨y, hy⟩
    exact ⟨ρ g y, (hup t g y).trans ((congrArg (ρF t g) hy).trans (hj t g x).symm)⟩
  have hι : ∀ t g x, ((X.Θ t).comp (X.jR t)) (A.leftGroupActionRight t g x) = ρ g (((X.Θ t).comp (X.jR t)) x) := by
    intro t g x
    exact (congrArg (X.Θ t) (hj t g x)).trans (hΘ t g _)
  intro t
  rw [range_toF, range_toF]
  refine image_le_of_type (A.leftGroupActionRight t) (A.leftGroupActionRight A.μ0) ρ ((X.Θ t).comp (X.jR t)) ((X.Θ A.μ0).comp (X.jR A.μ0))
    (hι t) (hι A.μ0) (X.Z t) (X.Z A.μ0) (hZ t) (hZ A.μ0) A.X hX P ψ hgen ?_ P' ψ'
  intro y hy
  have h' := h t
  rw [range_toF, range_toF] at h'
  obtain ⟨y₀, hy₀, e⟩ := h' y hy
  exact ⟨y₀, hy₀.1, e⟩
end GlobalTheory.OneForm
