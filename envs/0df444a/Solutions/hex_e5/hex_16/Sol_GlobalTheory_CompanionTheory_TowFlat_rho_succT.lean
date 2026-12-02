-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.rho_succT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:58:07.258794+00:00
-- url     : https://prove2.me/submissions/8b825e65-7ffe-47fa-814a-d51259ec3a5d

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_9b.hex_5f.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_prj_H
import Theorems.hex_50.hex_8d.Thm_GlobalTheory_CompanionTheory_TowFlat_qred_prj_H
import Theorems.hex_a2.hex_c3.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_succ
import Theorems.hex_bf.hex_b6.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_rho
import Theorems.hex_ee.hex_04.Thm_GlobalTheory_CompanionTheory_TowFlat_psi_r

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
variable (l : ℕ) (Kt : ℕ → Cx.{1} W) (ψ : ∀ n, Cx.Hom (Kt n) (quo l (Kt (n + 1)) n) (RingHom.id W))
variable {l Kt ψ}
variable (hψ : ∀ n j, Function.Bijective ((ψ n).mapH j))
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution (hF : ∀ c, FlatL l c (Kt c)) (hq : ∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j))
    (j c b : ℕ) (h : b ≤ c) (x : (Kt (c + 1)).H j) :
    rhoT hF hq j (c + 1) b x = rhoT hF hq j c b ((tsys l Kt ψ hψ j).r c x) := by
  have h' : b ≤ c + 1 := h.trans (Nat.le_succ c)
  apply (theta_bij hF hq j h').1
  rw [theta_rho hF hq j h', theta_succ l Kt ψ j h h', theta_rho hF hq j h, qred_prj_H, psi_r, redg_prj_H]
end GlobalTheory.CompanionTheory.TowFlat
