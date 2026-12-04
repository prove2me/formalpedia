-- Prove2me | Theorems.hex_06.hex_5e.Thm_Formalism_L2_SG_Pf_LocOrbCut_wt_gen
-- name    : Formalism.L2.SG.Pf.LocOrbCut.wt_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:39.331503+00:00
-- url     : https://prove2.me/theorems/065e45bd-5fbd-56ed-b582-0d739bb63849
-- title:
--   Loc Orb Cut: wt gen
-- statement:
--   The Loc Orb Cut construction uses the wt gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L447-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L447-L504

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable [IsTopologicalRing E]

theorem Formalism.L2.SG.Pf.LocOrbCut.wt_gen (M : Loc.Model F E) (hOK : M.OK) {m : ℕ} (a : Loc.Pt E (m + 1)) (Z0 : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
    (hZ0 : ∀ i j, Z0 i j ∈ M.R) :
    (Function.support (fun q : Formalism.FourierDecayAlt.A5.Cos M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a) =>
      if zQ M.R a q ∈ orbR M Z0 then (1 : ℂ) else 0)).Finite ∧
    (wtZ M a (orbR M Z0) : ℂ) =
      ∑ᶠ q : Formalism.FourierDecayAlt.A5.Cos M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a), if zQ M.R a q ∈ orbR M Z0 then (1 : ℂ) else 0 := by sorry
