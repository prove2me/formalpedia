-- Prove2me | solution 1 for LateralTheory.E.L_prim_locPf.algPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:13:50.612433+00:00
-- url     : https://prove2.me/submissions/3698bcd5-f406-44e3-90a8-0f36061f8146

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Theorems.hex_a9.hex_2b.Thm_LateralTheory_E_L_prim_locPf_prim_pow_q
import Theorems.hex_23.hex_e6.Thm_LateralTheory_E_L_prim_locPf_ee_kill
import Theorems.hex_42.hex_7d.Thm_LateralTheory_E_L_prim_locPf_ee_sum
import Theorems.hex_2f.hex_d1.Thm_LateralTheory_E_L_prim_locPf_ee_nil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
namespace LateralTheory.E.L_prim_locPf
theorem _root_.solution : AlgPow := by
  intro q _ A _ ζ ξ
  refine ⟨Set.range fun a : Fin q => ee ζ ξ.1 a, ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one, ← ee_sum ζ ξ.1, Finset.sum_range]
    exact Ideal.sum_mem _ fun a _ => Ideal.subset_span ⟨a, rfl⟩
  · rintro f ⟨a, rfl⟩
    by_cases hc : (a : ℕ).Coprime q
    · refine ⟨ZMod.unitOfCoprime a hc, 1, ?_⟩
      have hv : ((ZMod.unitOfCoprime (a : ℕ) hc : (ZMod q)ˣ) : ZMod q).val = a := by
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt a.2]
      rw [hv, pow_one]
      exact ee_kill ζ ξ.1 (prim_pow_q ξ) a
    · obtain ⟨n, hn⟩ := ee_nil ζ ξ a hc
      exact ⟨1, n, by rw [hn, zero_mul]⟩
end LateralTheory.E.L_prim_locPf
