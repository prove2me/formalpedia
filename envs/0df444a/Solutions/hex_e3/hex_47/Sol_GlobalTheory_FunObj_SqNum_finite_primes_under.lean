-- Prove2me | solution 1 for GlobalTheory.FunObj.SqNum.finite_primes_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:12:45.5066+00:00
-- url     : https://prove2.me/submissions/07ecf156-724e-488e-adc5-dff59cbb5a46

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7e.hex_67.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafHypothesesConst
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Theorems.hex_61.hex_af.Thm_GlobalTheory_FunObj_SqNum_prime_unique
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.DivisionValues (vw)
open Formalism.PairingDivisionLocalBalance (wt)
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.FunObj.SqNum
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {σ}
namespace GlobalTheory.FunObj.SqNum
theorem _root_.solution {p : Formalism.PairingDivisionLocalBalance.Pl K → Prop} (h : {w | p w}.Finite) :
    {l : ℕ | l.Prime ∧ ∃ w, p w ∧ (l : 𝓞 K) ∈ w.asIdeal}.Finite := by
  refine (h.biUnion (t := fun w => {l : ℕ | l.Prime ∧ (l : 𝓞 K) ∈ w.asIdeal}) fun w _ =>
    Set.Subsingleton.finite fun l hl l' hl' => prime_unique hl.1 hl'.1 hl.2 hl'.2).subset ?_
  rintro l ⟨hl, w, h, h'⟩
  exact Set.mem_biUnion (x := w) h ⟨hl, h'⟩
end GlobalTheory.FunObj.SqNum
