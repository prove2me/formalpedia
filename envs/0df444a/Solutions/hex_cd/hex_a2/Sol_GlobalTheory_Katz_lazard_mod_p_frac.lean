-- Prove2me | solution 1 for GlobalTheory.Katz.lazard_mod_p_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:44:04.59682+00:00
-- url     : https://prove2.me/submissions/befeb0c5-ba52-4612-964a-bc0c77799023

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOneStatement
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneousStatement
import Definitions.hex_eb.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousCocycleAdditiveLawReductionCoboundaryStatement
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRulesStatement
import Definitions.hex_6f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionCommutesFormalGroupLawCoboundariesStatement
import Definitions.hex_2c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LazardAdditiveLawWittVectorFractionFieldModP
import Theorems.hex_7f.hex_3a.Thm_GlobalTheory_Katz_LazardModP_exists_pow_smul_mem
import Theorems.hex_3e.hex_8f.Thm_GlobalTheory_Katz_LazardModP_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz
namespace GlobalTheory.Katz
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (d N : ℕ) (e : MvPowerSeries (Fin d ⊕ Fin d) (Fr p k)), 2 ≤ N →
    (∀ γ : Fin d ⊕ Fin d →₀ ℕ, γ.degree ≠ N → coeff γ e = 0) →
    cob2 (addLaw (Fr p k) d) e ∈ intBy p k _ p → swap e - e ∈ intBy p k _ p →
    ∃ h : MvPowerSeries (Fin d) (Fr p k), (∀ α : Fin d →₀ ℕ, α.degree ≠ N → coeff α h = 0) ∧
      e - cob1 (addLaw (Fr p k) d) h ∈ intBy p k _ p := by
  intro p _ k _ _ _ d N e hN he hcb hsw
  obtain ⟨m, hm⟩ := LazardModP.exists_pow_smul_mem p k e he
  exact LazardModP.step p k d N hN m e he hcb hsw hm
end GlobalTheory.Katz
