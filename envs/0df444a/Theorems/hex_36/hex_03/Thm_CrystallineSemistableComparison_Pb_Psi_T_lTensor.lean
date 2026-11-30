-- Prove2me | Theorems.hex_36.hex_03.Thm_CrystallineSemistableComparison_Pb_Psi_T_lTensor
-- name    : CrystallineSemistableComparison.Pb.Psi.T_lTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:31.477328+00:00
-- url     : https://prove2.me/theorems/360330ab-3d35-4582-8a50-2b90c82b018d
-- title:
--   Psi: T l Tensor
-- statement:
--   The Psi construction uses the T l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/TLTensor.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/TLTensor.lean#L39-L41

import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PsiApply
import Definitions.hex_a0.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingSmulLeftStatement
import Definitions.hex_13.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingSmulDualStatement
import Definitions.hex_08.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingGaloisEquivariantStatement
import Definitions.hex_f1.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingFrobeniusCompatStatement
import Definitions.hex_86.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingLTensorNaturalityStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingBasisEvalStatement
import Definitions.hex_e1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEvalFixedOfFixedStatement
import Definitions.hex_0d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TLTensor
import Theorems.hex_85.hex_69.Thm_GlobalTheory_CompanionTheory_FrobPsi_T_lTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Psi
variable {W A C₀ : Type} [CommRing W] [CommRing A] [CommRing C₀] [Algebra W A]
  {K₀ : Type} [Field K₀] [Algebra W K₀] {L : Type 1} [AddCommGroup L] [Module W L]
  (c : A →+* C₀) (k : K₀ →+* C₀) (hk : ∀ w : W, k (algebraMap W K₀ w) = c (algebraMap W A w))

theorem CrystallineSemistableComparison.Pb.Psi.T_lTensor {L' : Type 1} [AddCommGroup L'] [Module W L'] (g : L' →ₗ[W] L) (f : Module.Dual K₀ (K₀ ⊗[W] L))
    (z : A ⊗[W] L') : T c k hk f (LinearMap.lTensor A g z) = T c k hk (f ∘ₗ g.baseChange K₀) z := by sorry
