-- Prove2me | Theorems.hex_36.hex_64.Thm_GlobalTheory_Core_Mi_LevRow_embA_mem_grpAt
-- name    : GlobalTheory.Core.Mi.LevRow.embA_mem_grpAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:26.410894+00:00
-- url     : https://prove2.me/theorems/36640328-70c1-5b8f-8260-e7894a3f5779
-- title:
--   Lev Row: emb A mem grp At
-- statement:
--   The Lev Row construction uses the emb A mem grp At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ColumnLevelIffRowLatticeKeptAtPlace.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ColumnLevelIffRowLatticeKeptAtPlace.lean#L26-L28

import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_f6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSecondModelStabilizerIffCarriesRowLatticeStatement
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SupportedStabilizerConjSatisfiesDeepCongruenceStatement
import Definitions.hex_05.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondModelFinitePartFrameActionMatrix
import Definitions.hex_fc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicPointInfiniteMatricesEqOneOfFinite
import Definitions.hex_46.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryClassRepresentativesBijective
import Definitions.hex_74.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingOrbitMemParabolicMulStabiliser
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslation
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_b3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstanceIotaReadoutRealTrivialStabilizerUnitary
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_08.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColumnLevelIffRowLatticeKeptAtPlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.LevRow
open GlobalTheory.FinPl.OrbitCoset

theorem GlobalTheory.Core.Mi.LevRow.embA_mem_grpAt {D : D7} {S S₀ A B : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (o : OrthDec S₀ A B) (P : GlobalTheory.FinPl.Pl D → Prop)
    {a : GA D A} (ha : a ∈ grpAt A P) : embA d o a ∈ grpAt S P := by sorry
