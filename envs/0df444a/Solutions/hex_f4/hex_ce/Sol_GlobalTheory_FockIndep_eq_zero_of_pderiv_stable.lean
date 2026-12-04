-- Prove2me | solution 1 for GlobalTheory.FockIndep.eq_zero_of_pderiv_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:16:41.067799+00:00
-- url     : https://prove2.me/submissions/8fa8be23-b5b4-4fa4-8937-84f39082eccc

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStru
import Definitions.hex_9c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDirectionalDerivFormulaAndSmooth
import Definitions.hex_8f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelation
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix Complex
open scoped Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockIndep
variable {ι X : Type} {A : ι → (X → ℂ) → (X → ℂ)} {P : (X → ℂ) → Prop}
namespace GlobalTheory.FockIndep
theorem _root_.solution {K : MvPolynomial ι ℂ → Prop} (hd : ∀ Q i, K Q → K (MvPolynomial.pderiv i Q))
    (hc : ∀ a, K (MvPolynomial.C a) → a = 0) (Q : MvPolynomial ι ℂ) (hQ : K Q) : Q = 0 := by
  have key : ∀ n : ℕ, ∀ Q : MvPolynomial ι ℂ, K Q → (∀ m : ι →₀ ℕ, n ≤ m.degree → Q.coeff m = 0) → Q = 0 := by
    intro n
    induction n with
    | zero => exact fun Q _ h => MvPolynomial.ext _ _ fun m => h m (Nat.zero_le _)
    | succ n ih =>
      intro Q hQ h
      have h1 : ∀ i, MvPolynomial.pderiv i Q = 0 := fun i => ih _ (hd Q i hQ) fun m hm => by
        rw [MvPolynomial.coeff_pderiv, h _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]
      have h2 : Q = MvPolynomial.C (Q.coeff 0) := by
        refine MvPolynomial.ext _ _ fun m => ?_
        rw [MvPolynomial.coeff_C]
        split_ifs with hm
        · rw [hm]
        · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hm)
          have hle : Finsupp.single i 1 ≤ m := by
            rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 hi
          have h3 := MvPolynomial.coeff_pderiv (i := i) Q (m - Finsupp.single i 1)
          rw [h1, tsub_add_cancel_of_le hle, MvPolynomial.coeff_zero] at h3
          exact (mul_eq_zero.1 h3.symm).resolve_right (Nat.cast_add_one_ne_zero _)
      rw [h2] at hQ ⊢
      rw [hc _ hQ, map_zero]
  refine key (Q.totalDegree + 1) Q hQ fun m hm => ?_
  refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
  exact hm
end GlobalTheory.FockIndep
