-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.nu_rT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:00:39.241425+00:00
-- url     : https://prove2.me/submissions/942b6a27-6beb-4515-ae27-9da3f1eab9fd

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_6c.hex_62.Thm_GlobalTheory_CompanionTheory_TowFlat_nug_qred
import Theorems.hex_13.hex_38.Thm_GlobalTheory_CompanionTheory_TowFlat_nug_redg
import Theorems.hex_a2.hex_c3.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_succ
import Theorems.hex_83.hex_91.Thm_GlobalTheory_CompanionTheory_TowFlat_nu_eq
import Theorems.hex_ee.hex_04.Thm_GlobalTheory_CompanionTheory_TowFlat_psi_r
import Theorems.hex_6c.hex_ee.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_theta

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
theorem _root_.solution (hF : ∀ c, FlatL l c (Kt c)) (j a c : ℕ) (h : a ≤ c) (y : (Kt (a + 1)).H j) :
    (tsys l Kt ψ hψ j).r c (nuT (ψ := ψ) hF j (a + 1) (c + 1) y) =
      nuT (ψ := ψ) hF j a c ((tsys l Kt ψ hψ j).r a y) := by
  have h1 : a + 1 ≤ c + 1 := Nat.succ_le_succ h
  have h2 : a ≤ c + 1 := h.trans (Nat.le_succ c)
  apply (hψ c j).1
  rw [psi_r, nu_eq hF j h1, nu_eq hF j h]
  have e1 : ∀ v : (quo l (Kt c) a).H j, (ψ c).mapH j ((mulc l (Kt c) h (fun i => (hF c i).1)).mapH j v) =
      (nug l (Kt (c + 1)) h).mapH j ((qred l (ψ c) h).mapH j v) := by
    intro v
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact congrArg Submodule.Quotient.mk (Subtype.ext (nug_qred (ψ c) h (fun i => (hF c i).1) j z.1).symm)
  have e2 : ∀ v : (quo l (Kt (c + 1)) (a + 1)).H j,
      (prj l (Kt (c + 1)) c).mapH j ((mulc l (Kt (c + 1)) h1 (fun i => (hF (c + 1) i).1)).mapH j v) =
      (nug l (Kt (c + 1)) h).mapH j ((redg l (Kt (c + 1)) (Nat.le_succ a)).mapH j v) := by
    intro v
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact congrArg Submodule.Quotient.mk (Subtype.ext (nug_redg _ h h1 (fun i => (hF (c + 1) i).1) j z.1).symm)
  rw [e1, e2, ← theta_succ l Kt ψ j h h2, redg_theta hψ j a (c + 1) h1 h2]
end GlobalTheory.CompanionTheory.TowFlat
