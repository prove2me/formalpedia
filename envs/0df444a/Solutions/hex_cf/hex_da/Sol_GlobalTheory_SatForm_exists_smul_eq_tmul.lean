-- Prove2me | solution 1 for GlobalTheory.SatForm.exists_smul_eq_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:58:42.358133+00:00
-- url     : https://prove2.me/submissions/55a28060-7fb0-4606-9e11-86379e988c0f

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_dd.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PDivisibleGroupsOverOC_97c621ad7119cb85
import Definitions.hex_bb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFreeStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeOneTmulEqZeroIff
import Theorems.hex_c3.hex_34.Thm_GlobalTheory_SatForm_isLocalizedModule_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatForm
variable {O C : Type} [CommRing O] [IsDomain O] [Field C] [Algebra O C] [IsFractionRing O C]
  {M N : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
namespace GlobalTheory.SatForm
theorem _root_.solution (z : C ⊗[O] M) :
    ∃ (s : O) (m : M), s ≠ 0 ∧ s • z = (1 : C) ⊗ₜ m := by
  haveI := isLocalizedModule_mk (O := O) (C := C) M
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors O) (TensorProduct.mk O C M 1) z
  exact ⟨s, m, nonZeroDivisors.ne_zero s.2, hs⟩
end GlobalTheory.SatForm
