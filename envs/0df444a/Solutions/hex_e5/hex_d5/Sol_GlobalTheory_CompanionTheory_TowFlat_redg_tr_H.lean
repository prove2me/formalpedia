-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.redg_tr_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:57:54.596404+00:00
-- url     : https://prove2.me/submissions/b625b224-334e-4fc6-b364-c6e656686764

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_11.hex_2c.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_tr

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
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution {b b' m : ℕ} (hbb : b ≤ b') (hb : b' ≤ m) {c : ℕ} (h : m ≤ c) (j : ℕ) (u : (quo l (Kt m) b').H j) :
    (redg l (Kt c) hbb).mapH j ((tr l Kt ψ hb h).mapH j u) =
      (tr l Kt ψ (hbb.trans hb) h).mapH j ((redg l (Kt m) hbb).mapH j u) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact congrArg Submodule.Quotient.mk (Subtype.ext (redg_tr l Kt ψ hbb hb h j z.1))
end GlobalTheory.CompanionTheory.TowFlat
