-- Prove2me | Theorems.hex_42.hex_f3.Thm_GlobalTheory_AdForm_Rebase_reads_rename
-- name    : GlobalTheory.AdForm.Rebase.reads_rename
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:37:38.845877+00:00
-- url     : https://prove2.me/theorems/42f35a1a-671b-557f-9548-a4758bfb7198
-- title:
--   Rebase: reads rename
-- statement:
--   The Rebase construction uses the reads rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ReadsRename.lean#L74-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ReadsRename.lean#L74-L100

import Mathlib
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_d5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteOrderChartsMiddleSteps
import Definitions.hex_24.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStepPointOfChartBasePoint
import Definitions.hex_1d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelCharacterRepsOnAdelicUnitaryPointsStatement
import Definitions.hex_dd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicUnitaryLiftOfChartBasePointStatement
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_e6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUnique
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberRepresentativeMovedAtTwistEqTupleFrames
import Definitions.hex_16.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReadsRename
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Rebase

theorem GlobalTheory.AdForm.Rebase.reads_rename {B : Base} {X : PreX B.toPre} {I : TC B X} {u : B.Word} {a : I.ι} {i : ℕ} {C C₀ : Type}
    {chOf₀ : (I.stp u a i).Cl → C₀} {Lb : C₀ → Submodule (𝓞 B.host.E) (Fin (B.R.N i) → B.host.E)}
    {U : C₀ → Subgroup (TC.GA B (B.R.N i))} {chi : ∀ β, U β →* ℂˣ} {y : (I.stp u a i).Cl → TC.GA B (B.R.N i)}
    {st : ∀ c, (I.stp u a i).Stab c → GL (Fin (B.R.N i)) B.host.E} {k : C₀ → TC.GA B (B.R.N i)}
    (h : I.Reads u a i chOf₀ Lb U chi y st k) (chOf : (I.stp u a i).Cl → C) (φ : C → C₀) (hφ : ∀ c, chOf₀ c = φ (chOf c))
    (hinj : Function.Injective φ) (hon : Function.Surjective chOf) :
    I.Reads u a i chOf (fun β => Lb (φ β)) (fun β => U (φ β)) (fun β => chi (φ β)) y st (fun β => k (φ β)) := by sorry
