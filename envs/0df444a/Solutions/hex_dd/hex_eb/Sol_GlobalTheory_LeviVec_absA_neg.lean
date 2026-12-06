-- Prove2me | solution 1 for GlobalTheory.LeviVec.absA_neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:34.779139+00:00
-- url     : https://prove2.me/submissions/817d074d-9291-4345-bb98-c7b666251ff0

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
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_Doubling_absE_conjUnit
import Theorems.hex_c5.hex_c2.Thm_GlobalTheory_LeviShift_absA_mul
import Theorems.hex_ac.hex_7b.Thm_GlobalTheory_LeviShift_absA_unit
import Theorems.hex_0b.hex_f3.Thm_GlobalTheory_LeviVec_detU_neg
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
theorem solution (u : SV (wittIndex V)) {g : GA D V} (hg : g ∈ parab D.sp.cm V (AF D.host.F) (Φ.sub u)) :
    absA D.host.F D.host.E (detU Φ D.sp.cm (AF D.host.F) (-u) g) *
      absA D.host.F D.host.E (detU Φ D.sp.cm (AF D.host.F) u g) = 1 := by
  have h := detU_neg Φ u hg
  set a := detU Φ D.sp.cm (AF D.host.F) (-u) g
  set b := detU Φ D.sp.cm (AF D.host.F) u g
  have hs : ∀ z, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig z) = z :=
    fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a e =>
      change a ⊗ₜ[D.host.F] star (star e) = _
      rw [star_star]
  have ha : IsUnit a := by
    have := (IsUnit.of_mul_eq_one _ h).map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig)
    rwa [hs] at this
  obtain ⟨a', ha'⟩ := ha
  have e : absA D.host.F D.host.E (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig a) = absA D.host.F D.host.E a := by
    rw [← ha', absA_unit, ← Doubling.absE_conjUnit D.sp.cm.sig, ← absA_unit]; rfl
  rw [← e, ← absA_mul, h]
  exact (absA_unit 1).trans (map_one _)
