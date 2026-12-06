-- Prove2me | solution 1 for GlobalTheory.LeviVec.exists_levi_vec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:12:17.701305+00:00
-- url     : https://prove2.me/submissions/a096d708-8680-4052-88cc-d2a1afdad0e2

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_d6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsAUnit
import Definitions.hex_f5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolic
import Definitions.hex_4e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviLogModulusVector
import Theorems.hex_c5.hex_c2.Thm_GlobalTheory_LeviShift_absA_mul
import Theorems.hex_de.hex_aa.Thm_GlobalTheory_LeviSign_levi_le
import Theorems.hex_dd.hex_eb.Thm_GlobalTheory_LeviVec_absA_neg
import Theorems.hex_41.hex_97.Thm_GlobalTheory_LeviVec_detU_res
import Theorems.hex_1c.hex_64.Thm_GlobalTheory_LeviVec_exists_vec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.LeviShift
noncomputable section
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LeviVec
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
open GlobalTheory.LeviSign
variable {D : D7} {V : HSp D} (Φ : WittFrame V)
theorem solution : ∀ (D : D7) (V : HSp D) (Φ : WittFrame V) (P : Finset (SV (wittIndex V))), IsPar P → ∀ m ∈ Φ.levi D.sp.cm (AF D.host.F) P, ∃ h : A0 (wittIndex V), ∀ u, vec u ∈ aP P → inner ℝ (vec u) h = - logDelta Φ u m := by
  intro D V Φ P hP m hm
  have hm' : ∀ u, vec u ∈ aP P → m ∈ parab D.sp.cm V (AF D.host.F) (Φ.sub u) := fun u hu =>
    (Subgroup.mem_inf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (levi_le Φ _ P u hu hm) u)
      (Finset.mem_singleton_self u))).1
  have hne : ∀ u, vec u ∈ aP P → (absA D.host.F D.host.E (detU Φ D.sp.cm (AF D.host.F) u m) : ℝ) ≠ 0 := fun u hu =>
    NNReal.coe_ne_zero.2 (right_ne_zero_of_mul_eq_one (absA_neg Φ u (hm' u hu)))
  refine exists_vec hP (fun u => - logDelta Φ u m) (fun u hu => ?_) fun u A hu h1 h2 => ?_
  · have h := congrArg NNReal.toReal (absA_neg Φ u (hm' u hu))
    rw [NNReal.coe_mul, NNReal.coe_one] at h
    simp only [logDelta]
    rw [eq_inv_of_mul_eq_one_left h, Real.log_inv]
  · simp only [logDelta]
    rw [detU_res Φ u A (hm' _ h1), absA_mul, NNReal.coe_mul, Real.log_mul (hne _ h1) (hne _ h2), neg_add]
