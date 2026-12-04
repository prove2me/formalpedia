-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.sc_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:42:57.548797+00:00
-- url     : https://prove2.me/submissions/4805b3f3-ae96-4313-9b26-112721b7ad2a

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr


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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {A : Sy.{w} R ι} {B : Sy.{w'} R ι} {a : ℕ} (σ : ∀ S : Finset ι, S.Nonempty → ((B.K S).H a →ₗ[R] (A.K S).H a))
    (h2 : ∀ {S T : Finset ι} (h : S ⊆ T) hS hT x, σ T hT ((B.res h).mapH a x) = (A.res h).mapH a (σ S hS x))
    (p : ℕ) (g : (B.coh a).cech.X p) : sc σ (p + 1) ((B.coh a).cech.d p g) = (A.coh a).cech.d p (sc σ p g) := by
  funext t
  rw [Cos.d_apply, Cos.d_apply]
  change σ (ent t) (ent_ne t) ((∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • (B.coh a).cech.δ p k g) t) = _
  rw [Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, map_zsmul]
  congr 1
  exact h2 (ent_comp t k.succAbove) (ent_ne _) (ent_ne t) (g _)
end GlobalTheory.CompanionTheory.OneSurjC
