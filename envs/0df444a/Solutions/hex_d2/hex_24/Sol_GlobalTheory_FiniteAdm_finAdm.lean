-- Prove2me | solution 1 for GlobalTheory.FiniteAdm.finAdm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:20:38.314552+00:00
-- url     : https://prove2.me/submissions/732776e9-6e21-447e-8083-d6ba260bca2b

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Theorems.hex_54.hex_b1.Thm_GlobalTheory_FiniteAdm_finite_classes_subset_admissible_of_goodO
import Theorems.hex_a8.hex_2f.Thm_GlobalTheory_FiniteAdm_finite_quotient
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open scoped Pointwise
open GlobalTheory GlobalTheory.FiniteAdm
namespace GlobalTheory.FiniteAdm
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P),
    S.CrysCalc → GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions.ExtCrys P → S.Closed → S.StdAdm → S.Lem0 S.Γ.W₀ → S.FinAdm := by
  intro l _ P S hC hE _ _ hL X i1 i2 i3
  have h1 : TwistCrys (P.PD S.K) S.O S.emb := hC.2.1
  have h2 := hE S.K S.LL S.n S.emb S.Γ.lam S.hyp.1
  have h3 := finite_classes_subset_admissible_of_goodO (GlobalTheory.LocalIntegers.good_integers l S.LL).1 (finite_quotient l S.LL) h2 h1 S.Γ
    S.hyp.1.2.2.2.2.2 S.D S.hyp.2.1 hC.2.2.1 X
  have h4 := h3 (hL X).1
  have h5 := h4 (fun Y j1 j2 j3 f c => ((@hL Y j1 j2 j3).2.2 X f c).1)
  exact h5
end GlobalTheory.FiniteAdm
