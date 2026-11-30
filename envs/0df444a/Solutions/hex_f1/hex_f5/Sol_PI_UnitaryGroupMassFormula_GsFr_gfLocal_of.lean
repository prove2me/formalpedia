-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gfLocal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:24.32281+00:00
-- url     : https://prove2.me/submissions/c8ee97eb-3b99-4ac4-960f-c21d183efaf4

import Definitions.hex_9d.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLocal
import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (hB : LocB) (hA : LocA) : GfLocal := by
  intro k r z z' hk hr hz hz' D0 g₀ hg₀ hG₀
  obtain ⟨O, bf, hO, hg₀O, hbf, hbP⟩ := hB k r z z' hk hr hz hz' D0 g₀ hg₀ hG₀
  obtain ⟨O', af, hsub, hO', hg₀O', haf, haP⟩ := hA k r z z' hk hr hz hz' D0 g₀ hg₀ hG₀ O bf hO hg₀O hbf hbP
  refine ⟨O', fun g => (af g, bf g), hO', hg₀O', haf.prodMk (hbf.mono hsub), ?_⟩
  intro g hgO hgG hgP
  exact ⟨(haP g hgO hgG hgP).1, (hbP g (hsub hgO) hgG hgP).1, (haP g hgO hgG hgP).2⟩
end PI.UnitaryGroupMassFormula.GsFr
