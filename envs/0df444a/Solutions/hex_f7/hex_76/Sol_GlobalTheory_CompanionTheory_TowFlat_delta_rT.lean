-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.delta_rT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:00:38.403907+00:00
-- url     : https://prove2.me/submissions/14d2ad07-4d9e-4467-b599-fec8302bb906

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_6c.hex_62.Thm_GlobalTheory_CompanionTheory_TowFlat_nug_qred
import Theorems.hex_13.hex_38.Thm_GlobalTheory_CompanionTheory_TowFlat_nug_redg
import Theorems.hex_a2.hex_c3.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_succ
import Theorems.hex_65.hex_bf.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_delta
import Theorems.hex_6c.hex_ee.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_theta
import Theorems.hex_33.hex_6c.Thm_GlobalTheory_CompanionTheory_LsRho_mapH_eq_self
import Theorems.hex_32.hex_ed.Thm_GlobalTheory_CompanionTheory_TowFlat_cn_nat
import Theorems.hex_60.hex_11.Thm_GlobalTheory_CompanionTheory_TowFlat_ses_flat
import Theorems.hex_8b.hex_d9.Thm_GlobalTheory_CompanionTheory_TowFlat_ses_red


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
    (j a b c : ℕ) (hc : a + b = c) (hc' : a + 1 + b = c + 1) (x : (Kt b).H j) :
    (tsys l Kt ψ hψ (j + 1)).r a (deltaG hF hq j (a + 1) b (c + 1) hc' x) = deltaG hF hq j a b c hc x := by
  have ha : a ≤ c := le_left hc
  have hb : b ≤ c := le_right hc
  have ha' : a ≤ c + 1 := ha.trans (Nat.le_succ c)
  have hb' : b ≤ c + 1 := hb.trans (Nat.le_succ c)
  apply (theta_bij hF hq (j + 1) ha').1
  rw [← redg_theta hψ (j + 1) a (c + 1) (le_left hc') ha', theta_delta hF hq j (a + 1) b (c + 1) hc',
    theta_succ l Kt ψ (j + 1) ha ha', theta_delta hF hq j a b c hc]
  have S2 := ses_red (hF (c + 1)) hc (Nat.le_succ c) ha hb
  have n1 := cn_nat (ses_flat (hF c) hc (le_left hc) (fun i => (hF c i).1)) S2
    (qred l (ψ c) ha) (ψ c) (qred l (ψ c) hb) j
    (fun y => nug_qred (ψ c) ha (fun i => (hF c i).1) (j + 1) y) (fun y => rfl) (theta l Kt ψ j hb x)
  have n2 := cn_nat (ses_flat (hF (c + 1)) hc' (le_left hc') (fun i => (hF (c + 1) i).1)) S2
    (redg l (Kt (c + 1)) (Nat.le_succ a)) (prj l (Kt (c + 1)) c) (Cx.Hom.id _) j
    (fun y => nug_redg _ ha (le_left hc') (fun i => (hF (c + 1) i).1) (j + 1) y) (fun y => rfl)
    (theta l Kt ψ j hb' x)
  rw [← n1, ← n2, ← theta_succ l Kt ψ j hb hb', mapH_eq_self (Cx.Hom.id _) j (fun _ => rfl)]
end GlobalTheory.CompanionTheory.TowFlat
