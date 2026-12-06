-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.Desc.IT.exists_prime_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:39.050724+00:00
-- url     : https://prove2.me/submissions/5b6bf767-844b-4abf-ac6e-bcf47654bedb

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_eb.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.Desc.IT
variable {K : Type} [Field K] [NumberField K]
namespace PositivityTheory.Rg.BcB.Desc.IT
theorem _root_.solution (P : HeightOneSpectrum (𝓞 K)) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P.asIdeal := by
  have hn : Ideal.absNorm P.asIdeal ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    exact P.ne_bot h
  have hmem := Ideal.absNorm_mem P.asIdeal
  rw [← Nat.prod_primeFactorsList hn, Nat.cast_list_prod, ← Multiset.prod_coe] at hmem
  obtain ⟨x, hx, hxP⟩ := (P.isPrime.multiset_prod_mem_iff_exists_mem _).mp hmem
  rw [Multiset.mem_coe, List.mem_map] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨q, Nat.prime_of_mem_primeFactorsList hq, hxP⟩
end PositivityTheory.Rg.BcB.Desc.IT
