-- Prove2me | solution 1 for GlobalTheory.JetBasic.jet_const_add_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:48:30.141973+00:00
-- url     : https://prove2.me/submissions/7bdfb6ac-381c-47d3-a42b-f195e70d5f64

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_c8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetLocalTruncKerSqAugment
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetBasic
open MvPolynomial
variable {S : Type} [Field S] {ρ : Type}
namespace GlobalTheory.JetBasic
theorem _root_.solution (m : ℕ) (x : Jet S ρ m) :
    ∃ c : S, ∃ n : Jet S ρ m, IsNilpotent n ∧ x = algebraMap S (Jet S ρ m) c + n := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨MvPolynomial.constantCoeff P, Ideal.Quotient.mk _ (P - C (MvPolynomial.constantCoeff P)), ?_, ?_⟩
  · refine ⟨m + 1, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (sub_const_mem_orig P) _
  · rw [map_sub, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
    ring
end GlobalTheory.JetBasic
