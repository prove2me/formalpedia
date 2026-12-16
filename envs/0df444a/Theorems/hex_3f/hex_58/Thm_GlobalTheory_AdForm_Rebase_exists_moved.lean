-- Prove2me | Theorems.hex_3f.hex_58.Thm_GlobalTheory_AdForm_Rebase_exists_moved
-- name    : GlobalTheory.AdForm.Rebase.exists_moved
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:31:00.802353+00:00
-- url     : https://prove2.me/theorems/3f589fce-d496-5b79-b47c-d4fdc1846a54
-- title:
--   Rebase: exists moved
-- statement:
--   The Rebase construction uses the exists moved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ReadsRename.lean#L227-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ReadsRename.lean#L227-L256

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
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_30.hex_69.Thm_GlobalTheory_Mem_Col2_IsPtOf_extTo
import Theorems.hex_63.hex_00.Thm_GlobalTheory_ThetaBaseChange_exists_moved
import Theorems.hex_af.hex_30.Thm_GlobalTheory_ZH_ClassWeight_exists_moved
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
variable {B : Base} {X : PreX B.toPre}
attribute [local instance] GlobalTheory.Mem.Col2.starE
set_option maxHeartbeats 2000000

theorem GlobalTheory.AdForm.Rebase.exists_moved {I : TC B X} (hI : I.Ok) (hP : TC.Pins B X) {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι}
    {Ch : ℕ → Type} (A : TwDat I l Z u a Ch) (hA : A.Is)
    (q : ∀ i, Ch i → Formalism.L2.Col.ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u i) (κ : ∀ i, Ch i → TC.GA B (B.R.N i))
    (hoff : ∀ i, i + 1 = B.R.m → ∀ β v, ¬ I.UnderQ a v → bc (prV (E := B.host.E) v) (κ i β) = 1)
    (hpt : ∀ i, i + 1 = B.R.m → ∀ β, TC.PtOf (A.kb i β * κ i β) (extTo I.SQ (q i β)))
    (hN : ∀ i, i + 1 = B.R.m → ∀ β, (q i β).deco.1.N = Formalism.L2.Col.stdLat B.fields.E (B.R.N i)) :
    ∃ A' : TwDat I l Z u a Ch, A'.Is ∧ A'.chr = A.chr ∧ A'.b0 = A.b0 ∧ (∀ i, i + 1 ≠ B.R.m → A'.kb i = A.kb i ∧ A'.p0 i = A.p0 i) ∧
      ∀ i, i + 1 = B.R.m → ∀ β, A'.kb i β = A.kb i β * κ i β ∧ (A'.p0 i β).1.1 = q i β ∧
        cosetIn (A'.p0 i β) = cosetIn (A.p0 i β) := by sorry
