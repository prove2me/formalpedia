-- Prove2me | Theorems.hex_33.hex_9c.Thm_GlobalTheory_Core_Mi_KTwoAwayLevel_conj_fix
-- name    : GlobalTheory.Core.Mi.KTwoAwayLevel.conj_fix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T22:24:41.931381+00:00
-- url     : https://prove2.me/theorems/339cc204-05e5-5bb5-b6cc-1ec5aad77970
-- title:
--   KTwo Away Level: conj fix
-- statement:
--   The KTwo Away Level construction uses the conj fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SupportedStabilizerConjSatisfiesDeepCongruence.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SupportedStabilizerConjSatisfiesDeepCongruence.lean#L23-L46

import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_7b.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTIota
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SupportedStabilizerConjSatisfiesDeepCongruence
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_10.hex_e4.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_FB_conj_fix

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
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.KTwoAwayLevel

theorem GlobalTheory.Core.Mi.KTwoAwayLevel.conj_fix {I : AutInst} {a y : I.Gf} (ha : a ∈ I.Kset) (hy : y ∈ I.Kset) (c : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)
    (hc : ∀ i j, c * (I.fmat y - 1) i j = (I.fmat y - 1) i j) {w : VA I} (hw : w ∈ I.Lf) :
    (I.fmat (a⁻¹ * y * a) - 1) *ᵥ w ∈ I.Lf ∧
      c • ((I.fmat (a⁻¹ * y * a) - 1) *ᵥ w) = (I.fmat (a⁻¹ * y * a) - 1) *ᵥ w := by sorry
