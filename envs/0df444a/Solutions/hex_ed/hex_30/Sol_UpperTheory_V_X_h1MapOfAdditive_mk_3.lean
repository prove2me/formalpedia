-- Prove2me | solution 3 for UpperTheory.V.X.h1MapOfAdditive_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:00:52.560687+00:00
-- url     : https://prove2.me/submissions/d60011ef-e22e-4388-a88a-f45ae0390260

import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.X
variable {R R' Γ N W : Type} [CommRing R] [CommRing R'] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [AddCommGroup W] [Module R' W] [TopologicalSpace W] [DiscreteTopology W]
  (τ : Representation R Γ N) (σ : Representation R' Γ W) (ι : N →+ W) (h : ∀ g n, ι (τ g n) = σ g (ι n))
theorem solution (z : Z1 τ) :
    h1MapOfAdditive τ σ ι h (Submodule.Quotient.mk z) = Submodule.Quotient.mk (cocycleMapOfEquivariant τ σ ι h z) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Submodule.Quotient.mk; try unfold cocycleMapOfEquivariant; first | rfl | ring | abel | norm_num | simp_all | grind)
