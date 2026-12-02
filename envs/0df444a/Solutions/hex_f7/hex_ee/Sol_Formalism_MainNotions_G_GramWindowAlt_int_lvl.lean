-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.int_lvl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:38:18.568478+00:00
-- url     : https://prove2.me/submissions/a872f00a-cfb2-4a22-a5cd-05c075a107f3

import Definitions.hex_0f.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LettersAtUPos
import Definitions.hex_fa.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_WinLvl
import Theorems.hex_ef.hex_fd.Thm_Formalism_MainNotions_G_GramWindowAlt_bnd_phisB
import Theorems.hex_c2.hex_b2.Thm_Formalism_GM_M_PhiIntegrality_bnd_mono
import Theorems.hex_6e.hex_46.Thm_Formalism_GM_ProjS_fockK_smul_left
import Theorems.hex_c1.hex_ff.Thm_Formalism_MainNotions_G_GramWindowAlt_Ljj_int
import Theorems.hex_78.hex_08.Thm_Formalism_MainNotions_G_GramWindowAlt_Ljj_val
import Theorems.hex_79.hex_cd.Thm_Formalism_MainNotions_G_GramWindowAlt_bnd_Xl
import Theorems.hex_c6.hex_2c.Thm_Formalism_MainNotions_G_GramWindowAlt_log_le_lgN
import Theorems.hex_66.hex_aa.Thm_Formalism_MainNotions_G_GramWindowAlt_norm_fock_le
import Theorems.hex_59.hex_70.Thm_Formalism_MainNotions_G_GramWindowAlt_one_le_p
import Theorems.hex_c5.hex_1f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_degFact_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM Formalism.GM.M.PhiIntegrality Formalism.MainNotions.G.SymmetricFormBlocks
open scoped Nat
variable (p : ℕ) [hp : Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (hB : G.BlockOK) (A : ℕ) (hdeg : ∀ x, G.LL.deg x ≤ 2 * A) (hBa : G.B ≤ 2 * A)
    (hz : ∀ i, G.T.z i ≤ 2 * A) (j : Fin G.T.t → ℕ) (jp : ℕ) (l : ℕ) (hl : l ≤ JN G jp)
    (u v : MvPolynomial (M.BVar N r G.T.t) ℚ_[p]) (hu : u ∈ Ljj p (r := r) G j jp) (hv : v ∈ Ljj p (r := r) G j jp) :
    ‖(p : ℚ_[p]) ^ (x0N p A r N G.T.t) *
      (mX (fun c => (Sum.inl (Fin.castSucc G.uPos, c) : M.BVar N r G.T.t)) (fun c => M.xiVar N r G.T.t c) (JN G jp) l
        (phisB p (r := r) G j jp u) v / (degFact G j jp : ℚ_[p]))‖ ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := one_le_p
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  have h1 := bnd_phisB p G hB A hdeg hz j jp u (Ljj_int p G j jp u hu)
  have h2 := bnd_Xl (fun c => (Sum.inl (Fin.castSucc G.uPos, c) : M.BVar N r G.T.t)) (fun c => M.xiVar N r G.T.t c)
    (JN G jp) l hl _ (by positivity) _ h1
  have hJ : JN G jp ≤ 2 * A := (min_le_right _ _).trans ((Nat.sub_le _ _).trans hBa)
  have hlog : Nat.log p (JN G jp) ≤ lgN p A r := by
    have := log_le_lgN p (r := r) A (JN G jp) (by omega)
    omega
  have h3 : Bnd ((p : ℝ) ^ (G.T.t * ((r + 1) * lgN p A r) + (r + 1) * lgN p A r)) _ :=
    bnd_mono h2 (by
      rw [← pow_add]
      exact pow_le_pow_right₀ hp1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlog) _))
  have h4 := norm_fock_le _ v (degFact G j jp) (degFact_ne_zero G j jp) _
    (((N + 1) * r + (G.T.t + 1) * 2) * lgN p A r) h3 (Ljj_int p G j jp v hv) (Ljj_val p G A hdeg hBa j jp v hv)
  rw [ProjS.fockK_smul_left] at h4
  have hx : G.T.t * ((r + 1) * lgN p A r) + (r + 1) * lgN p A r + ((N + 1) * r + (G.T.t + 1) * 2) * lgN p A r =
      x0N p A r N G.T.t := by
    unfold x0N; ring
  rw [hx] at h4
  unfold mX
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, div_eq_inv_mul (M.fockK _ _)]
  rw [inv_mul_le_iff₀ (pow_pos hp0 _), mul_one]
  exact h4
end Formalism.MainNotions.G.GramWindowAlt
