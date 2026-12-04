-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.longElt_corner_eq_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:57:37.92319+00:00
-- url     : https://prove2.me/submissions/6acf781c-803e-423c-b403-8ab65dc4e826

import Mathlib
import Definitions.hex_f9.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCyc
import Definitions.hex_89.hex_17.Def_Development_DiscreteGroups_GlobalIrreducibility_LongEltCornerEqCyc
import Theorems.hex_27.hex_9b.Thm_DiscreteGroups_sglob_DzRed_corner_cs_cs
import Theorems.hex_5e.hex_e1.Thm_DiscreteGroups_sglob_DzRed_corner_cs_last
import Theorems.hex_c2.hex_a1.Thm_DiscreteGroups_sglob_DzRed_corner_last_cs
import Theorems.hex_aa.hex_e9.Thm_DiscreteGroups_sglob_DzRed_corner_last_last
import Theorems.hex_88.hex_d6.Thm_DiscreteGroups_sglob_DzRed_longElt_mul_apply
import Theorems.hex_d4.hex_af.Thm_DiscreteGroups_sglob_DzRed_val_longElt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (m : ℕ) :
    longElt (m + 1) (ZMod g) * corner (longElt m (ZMod g)) = cyc g (m + 1) := by
  apply Units.ext
  ext i k
  rw [Units.val_mul, DzRed.longElt_mul_apply]
  show _ = if i = finRotate (m + 1) k then (1 : ZMod g) else 0
  have hrv : ((Fin.rev i : Fin (m + 1)) : ℕ) = m - i := by rw [Fin.val_rev]; omega
  have hil := i.isLt
  rcases Fin.eq_castSucc_or_eq_last (Fin.rev i) with ⟨d, hd⟩ | hd
  · rw [hd]
    have hdv : (d : ℕ) = m - i := by rw [← hrv, hd, Fin.coe_castSucc]
    have hdl := d.isLt
    rcases Fin.eq_castSucc_or_eq_last k with ⟨c, rfl⟩ | rfl
    · rw [DzRed.corner_cs_cs, DzRed.val_longElt]
      have hc : ((finRotate (m + 1) c.castSucc : Fin (m + 1)) : ℕ) = c + 1 := by
        rw [finRotate_succ_apply, Fin.val_add_one, if_neg (Fin.castSucc_lt_last c).ne, Fin.coe_castSucc]
      have hcl := c.isLt
      by_cases h : c = d.rev
      · rw [if_pos h, if_pos]
        ext
        rw [hc]
        have := congrArg Fin.val h
        rw [Fin.val_rev] at this
        omega
      · rw [if_neg h, if_neg]
        intro e
        apply h
        ext
        have := congrArg Fin.val e
        rw [hc] at this
        rw [Fin.val_rev]
        omega
    · rw [DzRed.corner_cs_last, if_neg]
      intro e
      have := congrArg Fin.val e
      rw [finRotate_succ_apply, Fin.last_add_one, Fin.val_zero] at this
      omega
  · rw [hd]
    have hi0 : (i : ℕ) = 0 := by
      have := congrArg Fin.val hd
      rw [hrv, Fin.val_last] at this
      omega
    rcases Fin.eq_castSucc_or_eq_last k with ⟨c, rfl⟩ | rfl
    · rw [DzRed.corner_last_cs, if_neg]
      intro e
      have := congrArg Fin.val e
      rw [finRotate_succ_apply, Fin.val_add_one, if_neg (Fin.castSucc_lt_last c).ne, Fin.coe_castSucc] at this
      omega
    · rw [DzRed.corner_last_last, if_pos]
      ext
      rw [finRotate_succ_apply, Fin.last_add_one, Fin.val_zero, hi0]
end DiscreteGroups.sglob.DzFe
