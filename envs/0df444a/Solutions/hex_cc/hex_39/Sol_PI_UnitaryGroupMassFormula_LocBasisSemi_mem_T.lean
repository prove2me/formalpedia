-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocBasisSemi.mem_T
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T08:46:53.87237+00:00
-- url     : https://prove2.me/submissions/e615dbc6-6aa3-4956-a12c-4ba8f4c3e79d

import Mathlib
import Definitions.hex_7e.hex_06.Def_Formalism_PeriodIntegrals_LocBasisSemi
import Definitions.hex_b3.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemilocalBasis_SmulMemOfMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocBasisSemi
variable (K : Type) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
variable {K p}
namespace PI.UnitaryGroupMassFormula.LocBasisSemi
theorem _root_.solution {t : 𝓞 K} (ht : t ∈ T K p) :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∃ u : 𝓞 K, (s : 𝓞 K) = u * t := by
  obtain ⟨z, hz, rfl⟩ := Submonoid.mem_map.mp ht
  have hz' : ¬ (p : ℤ) ∣ z := fun h => hz (Ideal.mem_span_singleton.mpr h)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z = n ∨ z = -n := ⟨z.natAbs, Int.natAbs_eq z⟩
  have hcop : Nat.Coprime n p := by
    refine Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => hz' ?_)
    have h' : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr h
    rcases hn with hn | hn <;> rw [hn]
    · exact h'
    · exact (dvd_neg).mpr h'
  refine ⟨n, hcop, ?_⟩
  rcases hn with hn | hn <;> subst hn
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩
end PI.UnitaryGroupMassFormula.LocBasisSemi
