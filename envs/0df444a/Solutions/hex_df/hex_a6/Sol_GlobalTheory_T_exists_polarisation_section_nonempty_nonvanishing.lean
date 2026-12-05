-- Prove2me | solution 1 for GlobalTheory.T.exists_polarisation_section_nonempty_nonvanishing
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:00:04.639428+00:00
-- url     : https://prove2.me/submissions/c4a0f963-f45d-4ec0-9be6-e608d0a18ab0

import Mathlib
import Definitions.hex_75.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisationSectionNonemptyNonvanishing
import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_cf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisationSectionNonemptyNonvanishingStatement
import Theorems.hex_58.hex_dc.Thm_GlobalTheory_FibreTheta_exists_sec_nonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem solution : ∀ (S : Scheme.{0}) (P : PolAV S) (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ S), IsIntegral (Over.mk t ⊗ P.A).left → ∃ θ : LB.Sec (LB.LinComb P.L (K := Fin 1) ![(snd (Over.mk t) P.A).left] ![1]), (nonzeroLocus θ : Set (Over.mk t ⊗ P.A).left).Nonempty := by
  first | exact @GlobalTheory.FibreTheta.exists_sec_nonempty | exact GlobalTheory.FibreTheta.exists_sec_nonempty | (intros; apply GlobalTheory.FibreTheta.exists_sec_nonempty <;> assumption)
