-- Prove2me | solution 1 for GlobalTheory.TateGlue.sys_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:13:21.89241+00:00
-- url     : https://prove2.me/submissions/4d5e665b-a39f-4678-a3cc-71c20a9e185f

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
import Theorems.hex_d2.hex_ba.Thm_GlobalTheory_TateGlue_eq_of_pow_eq
import Theorems.hex_44.hex_42.Thm_GlobalTheory_TateGlue_tower_add
import Theorems.hex_94.hex_48.Thm_GlobalTheory_TateGlue_cop
import Theorems.hex_fa.hex_c6.Thm_GlobalTheory_TateGlue_sys_left
import Theorems.hex_64.hex_b0.Thm_GlobalTheory_TateGlue_sys_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue
namespace GlobalTheory.TateGlue
theorem _root_.solution {G : Type} [CommGroup G] {p : ℕ} (hp : p.Prime) {f g : ℕ → G} (hf : ∀ r, f r ^ (p ^ r) = 1)
    (hg : ∀ n, 0 < n → n.Coprime p → g n ^ n = 1) (hf' : ∀ r, f (r + 1) ^ p = f r)
    (hg' : ∀ n m, 0 < n → 0 < m → (n * m).Coprime p → g (n * m) ^ m = g n) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    sys p f g (n * m) ^ m = sys p f g n := by
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have hl := sys_left hp hf hg hnm
  have hr := sys_right hp hf hg hnm
  have hfac : (n * m).factorization p = n.factorization p + m.factorization p := by
    rw [Nat.factorization_mul hn.ne' hm.ne']; rfl
  have hc := Nat.ordCompl_mul n m p
  have hcp := (Nat.coprime_ordCompl hp hnm.ne').symm
  rw [hc] at hl hr hcp
  rw [hfac] at hl hr
  have hm' := Nat.ordProj_mul_ordCompl_eq_self m p
  have hnp := Nat.ordCompl_pos p hn.ne'
  have hmp := Nat.ordCompl_pos p hm.ne'
  refine eq_of_pow_eq (cop hp hn) ?_ ?_
  · rw [sys_left hp hf hg hn, ← tower_add p f hf' _ (m.factorization p), ← hl, ← pow_mul, ← pow_mul]
    congr 1
    generalize n / p ^ n.factorization p = a at *
    generalize m / p ^ m.factorization p = b at *
    generalize p ^ m.factorization p = c at *
    rw [← hm']; ring
  · rw [sys_right hp hf hg hn, ← hg' _ _ hnp hmp hcp, ← hr, ← pow_mul, ← pow_mul, pow_add]
    congr 1
    generalize m / p ^ m.factorization p = b at *
    generalize p ^ m.factorization p = c at *
    rw [← hm']; ring
end GlobalTheory.TateGlue
