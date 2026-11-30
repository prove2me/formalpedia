-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocC.iF_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:21.014151+00:00
-- url     : https://prove2.me/submissions/870e52df-fd33-4d2b-8691-41171538f9da

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_19.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepsSumEqZero
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_33.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntertwinerOfEquiv
import Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
import Theorems.hex_31.hex_14.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_phi_translate
import Theorems.hex_3b.hex_a2.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_smInt_translate
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] GlobalTheory.CompanionTheory.BZPhiPG.LocC.instMSpi
attribute [local instance] GlobalTheory.CompanionTheory.BZPhiPG.LocC.instBSpi
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (w : XS τ σ) (c : Fin (i + 1) → k)
    (d₁ : Fin (t + 1) → k) :
    iF ψ (cInd (HPG k (i + 1) (t + 1)) (sigX τ σ) (uEl k i t c d₁) w) =
      ((Circle.toUnits (ψ (d₁ (Fin.last t))) : ℂˣ) : ℂ) • rU τ σ (Multiplicative.ofAdd c) (iF ψ w) := by
  have e : phi ψ (cInd (HPG k (i + 1) (t + 1)) (sigX τ σ) (uEl k i t c d₁) w) =
      ((((Circle.toUnits (ψ (d₁ (Fin.last t))) : ℂˣ) : ℂ) • rU τ σ (Multiplicative.ofAdd c)) ∘ phi ψ w) ∘
        fun d => d + d₁ := funext fun d => phi_translate ψ w c d₁ d
  exact (congrArg (smInt (muD k (t + 1))) e).trans (smInt_translate _ (phi_lc ψ hψ w) (phi_cs ψ w) d₁)
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
