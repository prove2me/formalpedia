-- Prove2me | Theorems.hex_02.hex_d5.Thm_GlobalTheory_FrameLog_update_par
-- name    : GlobalTheory.FrameLog.update_par
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:45:21.330832+00:00
-- url     : https://prove2.me/theorems/02d5d946-8af1-5594-83b7-85608ecf5c05
-- title:
--   Frame Log: update par
-- statement:
--   The Frame Log construction uses the update par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L495-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L495-L533

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E N)
variable {X}
open scoped Matrix.Norms.Elementwise

theorem GlobalTheory.FrameLog.update_par {R : Frame X.Ψ N → ℂ} (hR : DifferentiableOn ℂ R X.dom)
    (hB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ N, R (rmul x b) = R x) [DecidableEq X.Ψ] {x : Frame X.Ψ N} (hx : x ∈ X.dom)
    (τ : X.Ψ) {g : Matrix (Fin N) (Fin N) ℂ} (hg : Par X.p0 g) :
    R (ofMat fun ρ => if ρ = τ then mat x τ * g else mat x ρ) = R x := by sorry
