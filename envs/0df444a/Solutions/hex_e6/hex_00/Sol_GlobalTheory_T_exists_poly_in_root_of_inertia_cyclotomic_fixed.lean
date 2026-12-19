-- Prove2me | solution 1 for GlobalTheory.T.exists_poly_in_root_of_inertia_cyclotomic_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T16:15:19.96335+00:00
-- url     : https://prove2.me/submissions/88510073-12fd-4b02-b0f8-e1b99753209f

import Mathlib
import Definitions.hex_0d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolyInRootOfInertiaCyclotomicFixed
import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_cd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolyInRootOfInertiaCyclotomicFixedStatement
import Theorems.hex_67.hex_80.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_coeffs
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_0a.hex_96.Thm_Formalism_L2_SG_Pf_LatEx_coeffs
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_1f.hex_67.Thm_GlobalTheory_InertiaCycFixed_exists_poly_of_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω) (m : ℕ) (ζ : Ω), IsPrimitiveRoot ζ (l ^ m) → ∀ u : Ω, (∀ s ∈ Ine (F := ℚ) A, cycMod ℚ Ω l m s = 1 → s u = u) → ∃ Q : Polynomial Ω, (∀ x ∈ Q.coeffs, ∀ s ∈ Ine (F := ℚ) A, s x = x) ∧ Q.eval ζ = u := by
  first | exact @GlobalTheory.InertiaCycFixed.exists_poly_of_fixed | exact GlobalTheory.InertiaCycFixed.exists_poly_of_fixed | (intros; apply GlobalTheory.InertiaCycFixed.exists_poly_of_fixed <;> assumption)
end _root_.GlobalTheory.T
