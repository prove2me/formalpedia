-- Prove2me | Theorems.hex_44.hex_7d.Thm_GlobalTheory_LatJet_An_Chain_iteratedFDeriv_comp_clm
-- name    : GlobalTheory.LatJet.An.Chain.iteratedFDeriv_comp_clm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:36:38.036548+00:00
-- url     : https://prove2.me/theorems/447d3ba7-2f12-5e67-acc7-fd2d7f736cdf
-- title:
--   Chain: iterated FDeriv comp clm
-- statement:
--   The Chain construction uses the iterated FDeriv comp clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivCompCongr.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivCompCongr.lean#L68-L79

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivCompCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical Topology ContDiff
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.Chain
variable {I : Type} [Fintype I]

theorem GlobalTheory.LatJet.An.Chain.iteratedFDeriv_comp_clm {f : (I → ℂ) → ℂ} (hf : ContDiffAt ℂ ω f 0) (A : (I → ℂ) →L[ℂ] (I → ℂ))
    (k : ℕ) : iteratedFDeriv ℂ k (f ∘ A) 0 = (iteratedFDeriv ℂ k f 0).compContinuousLinearMap fun _ => A := by sorry
