-- Prove2me | Theorems.hex_09.hex_d5.Thm_GlobalTheory_SourceLaw_levelDatum_target_under_sourceLevel_element
-- name    : GlobalTheory.SourceLaw.levelDatum_target_under_sourceLevel_element
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:06:45.860367+00:00
-- url     : https://prove2.me/theorems/09d5f4a4-451e-5d57-8246-67754860df31
-- title:
--   Source Law: level Datum target under source Level element
-- statement:
--   The Source Law construction uses the level Datum target under source Level element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteDatumSourceLevelCharacterLaw.lean#L30-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteDatumSourceLevelCharacterLaw.lean#L30-L73

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLevelDatumVectorTransformsByLevelCharacter
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_fb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPlacesDatumInvLeftMulTargetLevel
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDatumSourceLevelCharacterLaw
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SourceLaw
variable {D : D7}
open GlobalTheory.AdjDatumMove

theorem GlobalTheory.SourceLaw.levelDatum_target_under_sourceLevel_element (S T : HSp D) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D))
    (r t : ℕ) (ha : r ≤ T.rank) (hb : r ≤ S.rank) (hTS : T.rank ≤ S.rank) (ea : T.rank = r + 0 * t)
    (eb : S.rank = r + (0 + 1) * t)
    (Pg Q : Finset (Pl D.host.E)) (P : LevelP Pg r ℂ) (m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (e : AE D)
    (g : GA D S) (sg : finE S g ∈ St βS)
    (hG : ∀ PP ∈ Pg, redFn βS PP (finE S g) ∈ blockTri (blkOf r t))
    (hP : (fun PP : ↥Pg => upperLeftBlock hb (redFn βS PP.1 (finE S g))) ∈ P.H)
    (hQ : ∀ PP ∈ Q, redFn βS PP (finE S g) ∈ blockTri (blk2 T.rank)) (x : WO S T) :
    GlobalTheory.FinZeta.levDatum S T βS βT (Lev.datY T.rank r t 0 ha Pg ∅ P (fun _ _ => 1) (fun _ => 1) Lev.Frm.B) Q m e
                 (actO S T g⁻¹ 1⁻¹ x) =
      ((((P.chi ⟨_, hP⟩ * ∏ PP ∈ Pg, ∏ i ∈ Finset.range (0 + 1),
            m PP (dBlk (blkOf r t) (i + 1) (redFn βS PP (finE S g))))⁻¹ *
          ∏ PP ∈ Pg, m PP (Matrix.GeneralLinearGroup.det (redFn βS PP (finE S g))) : ℂˣ) : ℂ) *
        ∏ PP ∈ Q, (((m PP (Matrix.GeneralLinearGroup.det (upperLeftBlock hTS (redFn βS PP (finE S g))⁻¹)))⁻¹ : ℂˣ) : ℂ)) *
      GlobalTheory.FinZeta.levDatum S T βS βT (Lev.datY T.rank r t 0 ha Pg ∅ P (fun _ _ => 1) (fun _ => 1) Lev.Frm.B) Q m e x := by sorry
