-- Prove2me | solution 1 for GlobalTheory.SplitCharTrivial.eq_one_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:23:18.484466+00:00
-- url     : https://prove2.me/submissions/6bd2f7f0-97b5-4f15-83d0-fd821eb5f392

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_10.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NormOneApproximationAtLevelPrimes
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Theorems.hex_b6.hex_58.Thm_GlobalTheory_SplitCharTrivial_infHom_pInf
import Theorems.hex_a0.hex_da.Thm_GlobalTheory_SplitCharTrivial_finHom_pInf
import Theorems.hex_ed.hex_b5.Thm_GlobalTheory_SplitCharTrivial_eq_one_rat
import Theorems.hex_b7.hex_b2.Thm_GlobalTheory_Member_RatElt_rational_elements
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_01.hex_ea.Thm_GlobalTheory_RealApprox_weak_approx_real
import Theorems.hex_a0.hex_6e.Thm_GlobalTheory_UnRep_Space_herm_neg_eq
import Theorems.hex_22.hex_7c.Thm_GlobalTheory_UnRep_isUnE_eq_prod_refl
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {ν : GA D V →* Circle}
namespace GlobalTheory.SplitCharTrivial
theorem _root_.solution (hν : Continuous ν) (hq : ∀ γ ∈ GQ V, ν γ = 1)
    (hs : ∀ e, IsSplitIdem D e → ∀ g, SuppAt e V g → ν g = 1) (a : GA D V) (ha : a ∈ GinfC V) : ν a = 1 := by
  by_contra hne
  obtain ⟨γ, hγ, k, hk, h1, h2⟩ := GlobalTheory.RealApprox.weak_approx_real V a ha {g | ν g ≠ 1}
    (isOpen_ne_fun hν continuous_const) hne
  obtain ⟨-, -, -, -, c2, -, c1, gh, gd, -⟩ := GlobalTheory.Member.latHat_eq_hat_and_gram D V
  obtain ⟨r1, r2, -⟩ := GlobalTheory.Member.RatElt.rational_elements D V
  obtain ⟨γ', hγ'⟩ := (r1 γ).1 hγ
  obtain ⟨l, hl, e⟩ := GlobalTheory.UnRep.isUnE_eq_prod_refl _ _ (cF D) V.rank V.gramᵀ ⟨c2, c1, gh, gd⟩ γ'.1 fun x y => by
    have := r2 γ γ' hγ' x y
    rwa [GlobalTheory.UnRep.Space.herm_neg_eq, GlobalTheory.UnRep.Space.herm_neg_eq, neg_inj] at this
  have h3 := eq_one_rat hν hq hs l hl γ (by rw [← e]; exact congrArg Units.val hγ')
  have h4 : γ * k = pInf V γ := ga_ext V
    (by rw [infHom_pInf, map_mul, show infHom V k = 1 from hk, mul_one]) (by rw [finHom_pInf]; exact h2)
  exact h1 (by rw [h4, h3])
end GlobalTheory.SplitCharTrivial
