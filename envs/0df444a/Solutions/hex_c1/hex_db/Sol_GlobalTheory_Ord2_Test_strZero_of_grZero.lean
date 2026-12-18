-- Prove2me | solution 1 for GlobalTheory.Ord2.Test.strZero_of_grZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T12:02:00.712527+00:00
-- url     : https://prove2.me/submissions/4c092db0-18ba-45c8-8efd-8dc0fef6124c

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_88.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoStmt
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CohomologyInputsOfUnitary
import Theorems.hex_ad.hex_73.Thm_GlobalTheory_Ord2_Test_gr_of_triv
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Test
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.Test
theorem _root_.solution (W : R2 Ω l) (A : ValuationSubring Ω) (hW : ∀ s ∈ Dec (F := ℚ) A, mat W s 1 0 = 0)
    (h : GrZero W A) : StrZero W A := fun c hc hu ht => h c hc hu (gr_of_triv W A hW c ht)
end GlobalTheory.Ord2.Test
