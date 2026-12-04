-- Prove2me | Theorems.hex_33.hex_d5.Thm_GlobalTheory_AdTh_SplitClass_exists_rat_sub_mem
-- name    : GlobalTheory.AdTh.SplitClass.exists_rat_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:26:36.784006+00:00
-- url     : https://prove2.me/theorems/33d5a5b4-a6cc-51fb-aca1-cba6670f9067
-- title:
--   Split Class: exists rat sub mem
-- statement:
--   The Split Class construction uses the exists rat sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumSplitPlaceReadsThetaClassically.lean#L29-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumSplitPlaceReadsThetaClassically.lean#L29-L89

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_d3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxTranslateExponent
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassically
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.AdTh.SplitClass.exists_rat_sub_mem {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)}
    {Λ : AddSubgroup (WO S T)}
    (hΛ : ∃ U : Set (WO S T), IsOpen U ∧ ∀ u : WO S T, u.map (infPart D) = 0 → (u ∈ Λ ↔ u ∈ U))
    {u : WO S T} (hu : u ∈ latO S T LS LT fun _ => True) :
    ∃ γ, (LatVac.finTens 1 γ : WO S T) ∈ (latO S T LS LT fun _ => True) ∧ u - LatVac.finTens 1 γ ∈ Λ := by sorry
