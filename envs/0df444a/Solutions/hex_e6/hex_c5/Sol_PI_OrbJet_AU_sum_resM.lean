-- Prove2me | solution 1 for PI.OrbJet.AU.sum_resM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:26:24.474133+00:00
-- url     : https://prove2.me/submissions/c1849081-4317-4512-b3b3-a74156a65b8a

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_1b.hex_1e.Thm_PI_OrbJet_OrbW_posPl_eq_orbMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]
namespace PI.OrbJet.AU
theorem _root_.solution {γ : Type} {R : Finset (Pl D)} (hR : IsReps D p R) (m : Pl D × γ →₀ ℕ) :
    ∑ r ∈ R, mapDomain (pE D p r γ) (resM D p r m) = m := by
  ext ⟨z, c⟩
  rw [Finsupp.finset_sum_apply]
  obtain ⟨r0, ⟨hr0, e0, he0⟩, huniq⟩ := hR z
  have hx0 : ((z, c) : Pl D × γ) = pE D p r0 γ ((e0 : ZMod (nP D p)), c) := by
    show (z, c) = (orbMap D p r0 (e0 : ZMod (nP D p)), c)
    rw [← posPl_eq_orbMap, he0]
  rw [Finset.sum_eq_single r0]
  · rw [hx0, Finsupp.mapDomain_apply (pE D p r0 γ).injective]
    rfl
  · intro r hr hne
    apply Finsupp.mapDomain_notin_range
    rintro ⟨⟨s, c'⟩, hsc⟩
    apply hne
    apply huniq r
    refine ⟨hr, s.val, ?_⟩
    have hsc' : ((orbMap D p r s, c') : Pl D × γ) = (z, c) := hsc
    rw [← (Prod.mk.inj hsc').1]
    rfl
  · intro h
    exact absurd hr0 h
end PI.OrbJet.AU
