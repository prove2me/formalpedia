-- Prove2me | Theorems.hex_2a.hex_c4.Thm_P2M_ResidueKilled_Tr_posSum_growth__f1dbcf6a4874
-- name    : P2M_ResidueKilled_Tr_posSum_growth__f1dbcf6a4874
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:13:11.091289+00:00
-- url     : https://prove2.me/theorems/2ac4e231-5ea3-523a-8566-4cea8c62bd18
-- title:
--   P2 M Residue Killed Tr pos Sum growth  f1dbcf6a4874: P2 M Residue Killed Tr pos Sum growth  f1dbcf6a4874
-- statement:
--   The P2 M Residue Killed Tr pos Sum growth  f1dbcf6a4874 construction uses the P2 M Residue Killed Tr pos Sum growth  f1dbcf6a4874 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinContinuation/EisensteinChartSplitting/PositiveSumGrowth/GrowPf.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinContinuation/EisensteinChartSplitting/PositiveSumGrowth/GrowPf.lean#L13-L46

import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_62.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__ExistsNotEisContinues_c582e5c24844cc0f
import Definitions.hex_dd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalSiegelEisensteinModerateGrowthConvergenStatement
import Definitions.hex_0a.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_PositiveSumGrowth_GrowPf
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.AutomorphicL2Unitary
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ResidueKilled ResidueKilled.Tr

theorem P2M_ResidueKilled_Tr_posSum_growth__f1dbcf6a4874 (D : D7) (V : HSp D) (hV : 0 < V.rank) (a : GL (Fin V.rank) (AE D)) (ha : IsMaj V a)
    (hI : HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a)) (p : GA D (dblSp V)) (c : ℝ≥0) (hc : 0 < c)
    (h : GA D (dblSp V) → ℝ) (hh : ∀ x, h x = Real.log (hgt V a (x * p⁻¹)) + Real.log c) (t : ℝ)
    (ht : (V.rank : ℝ) < t) : ∃ (C : ℝ) (N : ℕ), ∀ g,
      ‖GlobalTheory.Eis.cosetSum (siegel V) (GQ (dblSp V)) (fun x => (Real.exp (t * h x) : ℂ)) g‖ ≤
        C * GlobalTheory.Grow.height (dblSp V) g ^ N := by sorry

alias «ResidueKilled».«Tr».«posSum_growth'» := P2M_ResidueKilled_Tr_posSum_growth__f1dbcf6a4874
