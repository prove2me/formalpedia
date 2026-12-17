-- Prove2me | Theorems.hex_24.hex_7e.Thm_GlobalTheory_FlagZ_Univ_step_incl
-- name    : GlobalTheory.FlagZ.Univ.step_incl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:16:04.701933+00:00
-- url     : https://prove2.me/theorems/247e6788-a936-52ba-8bcf-4b4ec9e23958
-- title:
--   Univ: step incl
-- statement:
--   The Univ construction uses the step incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StalkStepMono.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StalkStepMono.lean#L52-L53

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (freeModule)
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
variable (ι : Type) [Fintype ι] (N : ℕ)

theorem GlobalTheory.FlagZ.Univ.step_incl (τ : ι) (i : Fin N) : step ι N τ i ≫ incl ι N τ i.succ = incl ι N τ i.castSucc := by sorry
