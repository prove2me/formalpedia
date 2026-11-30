-- Prove2me | solution 1 for GlobalTheory.CuspDecay.mul_bounded_of_cuspForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:13:31.510884+00:00
-- url     : https://prove2.me/submissions/da717a5a-d77c-4562-8d82-6247abc423a6

import Mathlib
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Theorems.hex_07.hex_59.Thm_GlobalTheory_CuspDecay_IsRapidDecay_mul_bounded
import Theorems.hex_72.hex_c7.Thm_GlobalTheory_CuspDecay_exists_norm_le_height_pow
import Theorems.hex_43.hex_cc.Thm_GlobalTheory_CuspDecay_isRapidDecay_of_cuspForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDecay
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
namespace GlobalTheory.CuspDecay
theorem _root_.solution (hP : GlobalTheory.Published.CuspRapidDecay) (hθ : IsInfFam θ) {ψ φ : GA D V → ℂ}
    (hψ : IsAutFunSm θ V ψ) (h : IsAutFunSm θ V φ) (hc : IsCuspFun V φ) : ∃ B : ℝ, ∀ g, ‖ψ g‖ * ‖φ g‖ ≤ B := by
  obtain ⟨N, C, hC⟩ := exists_norm_le_height_pow hθ hψ
  exact (isRapidDecay_of_cuspForm hP hθ h hc).mul_bounded hψ.left hC
end GlobalTheory.CuspDecay
