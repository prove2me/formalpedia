-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.match_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:44:27.466326+00:00
-- url     : https://prove2.me/submissions/9b3b1f88-7b59-4a47-8b18-8dff9e7d3142

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Theorems.hex_49.hex_f9.Thm_DiscreteGroups_sglob_DzDig_N_eq
import Theorems.hex_7b.hex_b4.Thm_DiscreteGroups_sglob_DzDig_N_pos
import Theorems.hex_0e.hex_0e.Thm_DiscreteGroups_sglob_DzDig_count_shift
import Theorems.hex_23.hex_5c.Thm_DiscreteGroups_sglob_DzDig_cnt_zero
import Theorems.hex_eb.hex_bd.Thm_DiscreteGroups_sglob_DzDig_cnt_top
import Theorems.hex_68.hex_bb.Thm_DiscreteGroups_sglob_DzDig_exists_match

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution {p n k k' u : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (H : ∀ b : ℕ, Stick.dsum p ((u * k + b * ee p n) % (p ^ n - 1)) + Stick.dsum p (u * k' % (p ^ n - 1))
        = Stick.dsum p ((u * k' + b * ee p n) % (p ^ n - 1)) + Stick.dsum p (u * k % (p ^ n - 1))) :
    ∃ j < n, p ^ j * (u * k % (p ^ n - 1)) % (p ^ n - 1) / ee p n = u * k' % (p ^ n - 1) / ee p n := by
  have hNpos := N_pos hp hn
  have hx : u * k % (p ^ n - 1) < p ^ n - 1 := Nat.mod_lt _ hNpos
  have hx' : u * k' % (p ^ n - 1) < p ^ n - 1 := Nat.mod_lt _ hNpos
  have hcnt : ∀ c, c ≤ p - 1 →
      cnt p n (u * k % (p ^ n - 1)) c = cnt p n (u * k' % (p ^ n - 1)) c := by
    intro c hc
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · rw [cnt_zero, cnt_zero]
    rcases Nat.eq_or_lt_of_le hc with rfl | hc1
    · rw [cnt_top hp hn, cnt_top hp hn]
    have hb : p - 1 - c < p - 1 := by omega
    have hcb : p - 1 - (p - 1 - c) = c := by omega
    have s1 := count_shift (b := p - 1 - c) hp hn hx hb
    have s2 := count_shift (b := p - 1 - c) hp hn hx' hb
    rw [hcb, Nat.mod_add_mod] at s1 s2
    have s3 := H (p - 1 - c)
    have key : (p - 1) * cnt p n (u * k % (p ^ n - 1)) c
        = (p - 1) * cnt p n (u * k' % (p ^ n - 1)) c := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) key
  have hlt : u * k' % (p ^ n - 1) / ee p n < p - 1 := by
    apply Nat.div_lt_of_lt_mul
    rw [mul_comm (ee p n), ← N_eq hp]; exact hx'
  exact exists_match hx' (hcnt _ hlt.le) (hcnt _ hlt) hn
end DiscreteGroups.sglob.DzDig
