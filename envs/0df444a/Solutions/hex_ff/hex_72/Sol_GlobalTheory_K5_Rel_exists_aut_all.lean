-- Prove2me | solution 1 for GlobalTheory.K5.Rel.exists_aut_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:12:44.118856+00:00
-- url     : https://prove2.me/submissions/1507051d-67e9-415d-bd7b-2f349128c85d

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_00.hex_15.Thm_GlobalTheory_K5_TraceTower_exists_aut
import Theorems.hex_a6.hex_d8.Thm_GlobalTheory_K5_gal_finite_subcover
import Theorems.hex_24.hex_e1.Thm_P2M_GlobalTheory_K5_TraceTower_qq_pow__7f3beeea064a
import Theorems.hex_a0.hex_14.Thm_P2M_GlobalTheory_K5_TraceTower_zeta_pow__1abe62d90eea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Rel
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {T : Tower p Ω} {m s : ℕ} {τ γ : Gal p Ω}
namespace GlobalTheory.K5.Rel
theorem _root_.solution (hΩ : IsClo p Ω) (T : Tower p Ω) (a b : ℕ) (ha : ¬ p ∣ a) :
    ∃ g : Gal p Ω, ∀ n, g (T.ζ n) = T.ζ n ^ a ∧ g (T.qq n) = T.ζ n ^ b * T.qq n := by
  classical
  by_contra hcon
  push_neg at hcon
  choose lv hlv using hcon
  obtain ⟨F, hF⟩ := gal_finite_subcover p Ω hΩ (fun g => {T.ζ (lv g), T.qq (lv g)})
  obtain ⟨σ, h1, h2⟩ := TraceTower.exists_aut hΩ T (F.sup lv + 1) (by omega) a b ha
  obtain ⟨g, hg, hS⟩ := hF σ
  have hle : lv g ≤ F.sup lv + 1 := (Finset.le_sup hg).trans (Nat.le_succ _)
  have e1 : σ (T.ζ (lv g)) = T.ζ (lv g) ^ a := by
    rw [← TraceTower.zeta_pow' T hle, map_pow, h1, ← pow_mul, ← pow_mul, mul_comm]
  have e2 : σ (T.qq (lv g)) = T.ζ (lv g) ^ b * T.qq (lv g) := by
    rw [← TraceTower.zeta_pow' T hle, ← TraceTower.qq_pow' T hle, map_pow, h2, mul_pow, ← pow_mul,
      ← pow_mul, mul_comm b]
  exact hlv g (by rw [← hS _ (by simp), e1]) (by rw [← hS _ (by simp), e2])
end GlobalTheory.K5.Rel
