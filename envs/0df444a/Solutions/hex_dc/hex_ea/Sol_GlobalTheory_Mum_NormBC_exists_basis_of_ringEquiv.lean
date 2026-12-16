-- Prove2me | solution 1 for GlobalTheory.Mum.NormBC.exists_basis_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:24:08.394193+00:00
-- url     : https://prove2.me/submissions/9ffccfcb-4373-4ad8-89e5-ac6f85f4df90

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ef.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeAppOfFlatBaseChangeEqualised
import Definitions.hex_b9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormNotMemIffStatement
import Definitions.hex_1b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormBasicOpenFiniteFreeBaseChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.NormBC
open TensorProduct
theorem _root_.solution {S₀ A T₀ B : Type} [CommRing S₀] [CommRing A] [CommRing T₀]
    [CommRing B] [Algebra S₀ A] [Algebra S₀ T₀] [Algebra A B] {J : Type}
    (c : Module.Basis J S₀ T₀) (Φ : A ⊗[S₀] T₀ ≃+* B) (hΦ : ∀ a, Φ (a ⊗ₜ 1) = algebraMap A B a) :
    ∃ e : Module.Basis J A B, ∀ i, e i = Φ (1 ⊗ₜ c i) := by
  let L : (A ⊗[S₀] T₀) ≃ₗ[A] B :=
    { Φ.toAddEquiv with
      map_smul' := fun a t => by
        simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, hΦ] }
  refine ⟨(Algebra.TensorProduct.basis A c).map L, fun i => ?_⟩
  simp [L, Algebra.TensorProduct.basis_apply]
