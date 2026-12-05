-- Prove2me | solution 1 for GlobalTheory.TopSteps.ChiOne.exists_cl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:06:54.378433+00:00
-- url     : https://prove2.me/submissions/d2f69173-51c1-4b0a-b057-835c33ffa717

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
import Theorems.hex_a4.hex_60.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleCharUnramified_cocycle_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
theorem solution (c : H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤) : ∃ f hf, cl Γ f hf = c := by
  induction c using Submodule.Quotient.induction_on with
  | _ z =>
  have hlc : IsLocallyConstant (z : G → O ⊗[O] X) := z.2.1.1
  refine ⟨fun g => TensorProduct.lid O X ((z : G → O ⊗[O] X) g),
    ⟨hlc.comp _, fun g h => by
      simp only [GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.cocycle_add Γ X z g h, map_add]⟩, ?_⟩
  unfold cl
  congr 1
  apply Subtype.ext
  funext g
  show (1 : O) ⊗ₜ[O] TensorProduct.lid O X ((z : G → O ⊗[O] X) g) = (z : G → O ⊗[O] X) g
  rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
