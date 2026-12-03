-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal__E_pow_eq_one_iff_af9fc7dc500d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:04:12.654175+00:00
-- url     : https://prove2.me/submissions/51c1484a-b4fa-48bb-93bb-fd24c374187e

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Theorems.hex_48.hex_3a.Thm_P2M_Formalism_L2_LocGap_Gal__E_pow_coe_48c1f211f1e4
import Theorems.hex_09.hex_77.Thm_Formalism_L2_LocGap_Gal_pow_fixes_iff
import Theorems.hex_ad.hex_ed.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrobOn_pow_fixes_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (K : FinExt l) (i : ℕ) :
    σE K ^ i = 1 ↔ Module.finrank ℚ_[l] ↥(K0 K) ∣ i := by
  rw [← pow_fixes_iff (finiteDimensional_unramified_subfield K) (unramified_subfield_le_maxUnramified K) i]
  constructor
  · intro h x hx
    have := σE_pow_coe K i ⟨x, hx⟩
    rw [h] at this
    exact this.symm
  · intro h
    ext x
    rw [σE_pow_coe]
    exact h x x.2
end Formalism.L2.LocGap.Gal
