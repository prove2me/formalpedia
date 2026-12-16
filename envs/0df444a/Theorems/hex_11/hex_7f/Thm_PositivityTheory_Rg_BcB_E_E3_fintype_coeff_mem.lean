-- Prove2me | Theorems.hex_11.hex_7f.Thm_PositivityTheory_Rg_BcB_E_E3_fintype_coeff_mem
-- name    : PositivityTheory.Rg.BcB.E.E3.fintype.coeff_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T21:07:23.896656+00:00
-- url     : https://prove2.me/theorems/117f97a5-e5c5-54da-9d5f-f627007c23c0
-- title:
--   fintype: coeff mem
-- statement:
--   The fintype construction uses the coeff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/FiniteTypes/FintypeHolds.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/FiniteTypes/FintypeHolds.lean#L64-L71

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_b9.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_FiniteTypes_FintypeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open PositivityTheory.Rg.BcB.E.E3.fintype
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem PositivityTheory.Rg.BcB.E.E3.fintype.coeff_mem (W : Submodule ℂ (Kinf E N → ℂ)) (φ : Sm E N)
    (hφ : ∀ x, (fun k : Kinf E N => φ.1 (x * infGL E N (Unitary.toUnits k))) ∈ W) (g : GA E N) :
    (fun k : Kinf E N => (cptRep E N k φ).1 g) ∈ GlobalTheory.Published.AutFin.coeffSpan (sig W) := by sorry
