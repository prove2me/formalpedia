-- Prove2me | Theorems.hex_0e.hex_90.Thm_GlobalTheory_HodgeDomain_ddc_comp_holo
-- name    : GlobalTheory.HodgeDomain.ddc_comp_holo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:48:30.037578+00:00
-- url     : https://prove2.me/theorems/0e90e982-826c-5b2f-a8ba-6cb4f098a442
-- title:
--   Hodge Domain: ddc comp holo
-- statement:
--   The Hodge Domain construction uses the ddc comp holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcCompositionLeviForm.lean#L106-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcCompositionLeviForm.lean#L106-L139

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_9f.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradFPfA
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcCompositionLeviForm
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory.HodgeDomain.DdcChain

theorem GlobalTheory.HodgeDomain.ddc_comp_holo : ∀ (ι : Type) [Fintype ι] (p q d : ℕ) (F : Pt ι p q → ReciprocityTheory.L2DbarEstimates.V d)
    (u : ReciprocityTheory.L2DbarEstimates.V d → ℝ) (z : Pt ι p q),
    (∀ᶠ v in nhds (flat z), DifferentiableAt ℂ (fun w => F (unflat w)) v) → ContDiffAt ℝ 2 u (F z) →
    ∀ ξ, ddc (u ∘ F) z ξ = (ReciprocityTheory.L2DbarEstimates.leviV d (fun v => (u v : ℂ)) (F z)
      (fderiv ℂ (fun w => F (unflat w)) (flat z) (flat ξ)).ofLp).re / Real.pi := by sorry
