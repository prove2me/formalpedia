-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocC.avgVanish_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:17:44.151133+00:00
-- url     : https://prove2.me/submissions/cdf124bd-eff2-4e66-8e56-999c45d435b2

import Mathlib
import Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
import Definitions.hex_79.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCell
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_isOpen_ker_thL
import Theorems.hex_80.hex_4a.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_avgVanish_of_data
import Theorems.hex_33.hex_64.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Fib_fibre_isLocallyConstant_hasCompactSupport
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_exists_avg
import Theorems.hex_3b.hex_75.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_exists_polyBall_of_compact
import Theorems.hex_fb.hex_ba.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_exists_polyBall_of_qC
import Theorems.hex_97.hex_c3.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_exists_val_ge
import Theorems.hex_f7.hex_48.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_isCompact_Lball
import Theorems.hex_2e.hex_8b.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_twKer_one_mono
import Theorems.hex_b2.hex_ff.Thm_GlobalTheory_CompanionTheory_MirFourier_polyBall_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocC
open MeasureTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl GlobalTheory.CompanionTheory.MirFourier ValuativeRel
attribute [local instance] instMSpi instBSpi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ)
    (f : XS τ σ) (hq : qC τ σ (iF ψ f) = 0) :
    AvgVanish (HPG k (i + 1) (t + 1)) (sigX τ σ) (MirUin k ((i + 1) + t + 1)) (mirChar k ψ ((i + 1) + t)) f 1 := by
  obtain ⟨s₁, h₁⟩ := exists_polyBall_of_qC _ hq
  obtain ⟨s₂, h₂⟩ := exists_polyBall_of_compact
    (GlobalTheory.CompanionTheory.BZPhiPG.Fib.fibre_isLocallyConstant_hasCompactSupport k i t τ σ f 1).2
  obtain ⟨s, a, b⟩ := exists_val_ge s₁ s₂
  have hz : iF ψ f ∈ twKer (rU τ σ) (polyBall (i + 1) s) 1 := twKer_one_mono _ (polyBall_mono _ a) h₁
  have hF : ∀ d : Fin (t + 1) → k, evX f (dEmb k i t d * 1) ≠ 0 → Multiplicative.ofAdd d ∈ polyBall (t + 1) s :=
    fun d hd => polyBall_mono _ b (h₂ d (subset_tsupport _ hd))
  have hg := exists_avg (HPG k (i + 1) (t + 1)) (sigX τ σ) (Lball k i t s) (isCompact_Lball s)
    (thL ψ s) (isOpen_ker_thL ψ hψ s) f
  exact Exists.elim hg fun g h => avgVanish_of_data ψ hψ hτ hσ f s hz hF g h.1 h.2.1 h.2.2
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
