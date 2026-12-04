-- Prove2me | solution 1 for GlobalTheory.VacLoc.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:53:56.530128+00:00
-- url     : https://prove2.me/submissions/eaece8f2-35ee-4a38-bf11-1ef1d150bf63

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserActionStatement
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfFinite
import Definitions.hex_7b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmul
import Theorems.hex_19.hex_e1.Thm_GlobalTheory_VacLoc_mul_zero_of
import Theorems.hex_25.hex_eb.Thm_GlobalTheory_VacLoc_split_cases
import Theorems.hex_9a.hex_dc.Thm_GlobalTheory_VacLoc_cA_sum_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_79.hex_52.Thm_GlobalTheory_PlaceDatum_cross_eq_zero
import Theorems.hex_9d.hex_54.Thm_GlobalTheory_PlaceDatum_idempotent_eq_of_orthogonal_decomp
import Theorems.hex_aa.hex_8c.Thm_GlobalTheory_PlaceDatum_isUnit_natCast
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacLoc
variable {D : D7}
namespace GlobalTheory.VacLoc
theorem _root_.solution {P : Finset (Pl D.host.E)} {es : Pl D.host.E → AE D}
    (hes : ∀ PP ∈ P, Formalism.L2.NTheta.IsIdemAt (es PP) PP)
    (hc : (∑ PP ∈ P, es PP) * cA D (∑ PP ∈ P, es PP) = 0) {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F}
    (hε : IsPlaceIdem D v ε) {b : AE D} (hb : IsSplitIdem D b)
    (hbε : b + cA D b = algebraMap (AF D.host.F) (AE D) ε) :
    ∃ a : AE D, IsSplitIdem D a ∧ a + cA D a = algebraMap (AF D.host.F) (AE D) ε ∧ cA D (∑ PP ∈ P, es PP) * a = 0 ∧
      ∀ PP ∈ P, es PP = a ∨ (es PP * algebraMap (AF D.host.F) (AE D) ε = 0 ∧ es PP * a = 0) := by
  have hcross : ∀ i ∈ P, ∀ j ∈ P, es i * cA D (es j) = 0 :=
    GlobalTheory.PlaceDatum.cross_eq_zero (R := AE D) GlobalTheory.PlaceDatum.isUnit_natCast (cA D) es P (fun i hi => (hes i hi).1.1) hc
  have hz : ∀ a : AE D, IsSplitIdem D a → a + cA D a = algebraMap (AF D.host.F) (AE D) ε →
      algebraMap (AF D.host.F) (AE D) ε * a = a := fun a ha h => by
    rw [← h, add_mul, ha.1, mul_comm, ha.2.1, add_zero]
  by_cases h : ∃ Q ∈ P, es Q + cA D (es Q) = algebraMap (AF D.host.F) (AE D) ε
  · obtain ⟨Q, hQ, h⟩ := h
    have hq := (hes Q hQ).1
    refine ⟨es Q, hq, h, cA_sum_mul fun PP hPP => (mul_comm _ _).trans (hcross Q hQ PP hPP), fun PP hPP => ?_⟩
    have hp := (hes PP hPP).1
    rcases split_cases hp hε with k | k
    · exact Or.inl (GlobalTheory.PlaceDatum.idempotent_eq_of_orthogonal_decomp hp.1 hp.2.1 hq.1 hq.2.1 (k.trans h.symm) (hcross PP hPP Q hQ)
        (hcross Q hQ PP hPP))
    · exact Or.inr ⟨k.1, mul_zero_of (hz _ hq h) k.1⟩
  · have k := fun PP hPP => (split_cases (hes PP hPP).1 hε).resolve_left fun k => h ⟨PP, hPP, k⟩
    exact ⟨b, hb, hbε, cA_sum_mul fun PP hPP => mul_zero_of (hz _ hb hbε) (k PP hPP).2,
      fun PP hPP => Or.inr ⟨(k PP hPP).1, mul_zero_of (hz _ hb hbε) (k PP hPP).1⟩⟩
end GlobalTheory.VacLoc
