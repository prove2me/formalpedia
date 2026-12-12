-- Prove2me | Theorems.hex_26.hex_b5.Thm_GlobalTheory_FinPl_VLast_KernPf_om_core_eq_rankZero
-- name    : GlobalTheory.FinPl.VLast.KernPf.om_core_eq_rankZero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:47:41.239714+00:00
-- url     : https://prove2.me/theorems/26b5b00b-e733-56b8-b8db-71d86ef7d307
-- title:
--   Kern Pf: om core eq rank Zero
-- statement:
--   The Kern Pf construction uses the om core eq rank Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittDecompositionRankZeroExtRestriction.lean#L68-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittDecompositionRankZeroExtRestriction.lean#L68-L80

import Mathlib
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallQ
import Definitions.hex_e9.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentity
import Definitions.hex_eb.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HyperbolicZeroEmbeddingId
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionRankZeroExtRestriction
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing MeasureTheory GlobalTheory.FinPl.VLast
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.VLast GlobalTheory.FinPl.VLast.KernPf
variable {D : D7}

theorem GlobalTheory.FinPl.VLast.KernPf.om_core_eq_rankZero (ψ : AddChar (AF D.host.F) ℂ) {S S₀ T : HSp D} (e : HypDec S S₀ 0)
    (χS χT χS' χT' : (AE D)ˣ →* Circle) (om : Om S T) (om₁ om₂ : Om S₀ T)
    (h1 : IsWeilDatumO ψ S T χS χT om) (h1' : IsWeilDatumO ψ S₀ T χS χT om₁)
    (h2 : IsWeilDatumO ψ S T χS' χT' om) (h2' : IsWeilDatumO ψ S₀ T χS' χT' om₂)
    (Φ : WO S₀ T → ℂ) (hΦ : IsThetaFunO ψ S₀ T Φ) (g : GA D S₀) (h : GA D T) :
    om₁ (g, h) Φ 0 = om₂ (g, h) Φ 0 := by sorry
