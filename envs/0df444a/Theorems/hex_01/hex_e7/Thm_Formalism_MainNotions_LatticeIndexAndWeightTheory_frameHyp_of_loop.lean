-- Prove2me | Theorems.hex_01.hex_e7.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_frameHyp_of_loop
-- name    : Formalism.MainNotions.LatticeIndexAndWeightTheory.frameHyp_of_loop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:01:25.058682+00:00
-- url     : https://prove2.me/theorems/01e7ec1c-2f1c-5cf6-83a3-df95024e39ac
-- title:
--   Lattice Index And Weight Theory: frame Hyp of loop
-- statement:
--   The Lattice Index And Weight Theory construction uses the frame Hyp of loop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeIndexAndWeightTheory.lean#L160-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeIndexAndWeightTheory.lean#L160-L165

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_fa.hex_ab.Def_Formalism_ThetaLiftIndependence_Statement
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeIndexAndWeightTheory
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.LatticeIndexAndWeightTheory.frameHyp_of_loop {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u : D.what₂.Word} {C1 : ℝ}
    (Y : LoopTie D large₂ X u u C1) (t : D.s.Term u u) : FrameHyp X t := by sorry
