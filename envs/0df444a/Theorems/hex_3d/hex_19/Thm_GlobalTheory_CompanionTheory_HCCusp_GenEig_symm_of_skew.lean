-- Prove2me | Theorems.hex_3d.hex_19.Thm_GlobalTheory_CompanionTheory_HCCusp_GenEig_symm_of_skew
-- name    : GlobalTheory.CompanionTheory.HCCusp.GenEig.symm_of_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:39:35.964336+00:00
-- url     : https://prove2.me/theorems/3d19a867-cb3e-58a8-b823-5b9a61f18e1d
-- title:
--   Gen Eig: symm of skew
-- statement:
--   The Gen Eig construction uses the symm of skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CasimirAnnihilatedCuspFormsFiniteDimensional.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CasimirAnnihilatedCuspFormsFiniteDimensional.lean#L34-L44

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_36.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IteratedDerivOneP
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_b5.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CasimirAnnihilatedCuspFormsFiniteDimensional
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCCusp GlobalTheory.CompanionTheory.HCCusp.GenEig
open GlobalTheory.Cusp GlobalTheory.Mem.AutSpace GlobalTheory.SmoothForms
variable {D : D7} {θ : GlobalTheory.Mem.Th.InfF D} {V : HSp D}

theorem GlobalTheory.CompanionTheory.HCCusp.GenEig.symm_of_skew {M H : Type} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : M →ₗ[ℂ] H) {n₁ n₂ : ℕ} (P : Fin n₁ → Module.End ℂ M) (Q : Fin n₂ → Module.End ℂ M)
    (hP : ∀ a x y, ⟪ι (P a x), ι y⟫_ℂ = -⟪ι x, ι (P a y)⟫_ℂ)
    (hQ : ∀ b x y, ⟪ι (Q b x), ι y⟫_ℂ = -⟪ι x, ι (Q b y)⟫_ℂ) (x y : M) :
    ⟪ι ((∑ a, P a * P a - ∑ b, Q b * Q b) x), ι y⟫_ℂ = ⟪ι x, ι ((∑ a, P a * P a - ∑ b, Q b * Q b) y)⟫_ℂ := by sorry
