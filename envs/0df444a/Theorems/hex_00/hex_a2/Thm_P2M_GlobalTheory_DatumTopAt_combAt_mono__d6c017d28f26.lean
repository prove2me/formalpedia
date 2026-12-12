-- Prove2me | Theorems.hex_00.hex_a2.Thm_P2M_GlobalTheory_DatumTopAt_combAt_mono__d6c017d28f26
-- name    : P2M_GlobalTheory_DatumTopAt_combAt_mono__d6c017d28f26
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:53:51.82868+00:00
-- url     : https://prove2.me/theorems/00a20c39-9c86-5f47-9a32-25bfbbd9f7af
-- title:
--   P2 M Global Theory Datum Top At comb At mono  d6c017d28f26: P2 M Global Theory Datum Top At comb At mono  d6c017d28f26
-- statement:
--   The P2 M Global Theory Datum Top At comb At mono  d6c017d28f26 construction uses the P2 M Global Theory Datum Top At comb At mono  d6c017d28f26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DescentDataTopStep.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DescentDataTopStep.lean#L26-L27

import Mathlib
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_f8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaAtSeesawProductDatumEqVacuumCombinationsStatement
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_67.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedSplitPlaceOfIsHalfConjSum
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_a6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLatticeVacuumOfCarriesLatticeCompletions
import Definitions.hex_8f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentTopSelfDualStatement
import Definitions.hex_c2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentTopStepVectorStatement
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawCombinationsCompositeNeZeroOfVacuumStatement
import Definitions.hex_1b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataTopStep
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
noncomputable section
open GlobalTheory GlobalTheory.DatumTopAt
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem P2M_GlobalTheory_DatumTopAt_combAt_mono__d6c017d28f26 {P Q : GlobalTheory.FinPl.Pl D → Prop} (h : ∀ x, P x → Q x) {c : WO S T →₀ ℂ}
    (hc : GlobalTheory.FinPl.CombAt P c) : GlobalTheory.FinPl.CombAt Q c := by sorry

alias «GlobalTheory».«DatumTopAt».«combAt_mono'» := P2M_GlobalTheory_DatumTopAt_combAt_mono__d6c017d28f26
