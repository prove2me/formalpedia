-- Prove2me | Theorems.hex_22.hex_81.Thm_GlobalTheory_UnRep_Move_unimod_move
-- name    : GlobalTheory.UnRep.Move.unimod_move
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:38:56.184191+00:00
-- url     : https://prove2.me/theorems/22810dff-bd8e-5a87-9c02-a7e769963a30
-- title:
--   Move: unimod move
-- statement:
--   The Move construction uses the unimod move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsUnitaryCongruentLattice.lean#L98-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsUnitaryCongruentLattice.lean#L98-L112

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_5e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitantStatement
import Definitions.hex_9a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLatticeStatement
import Definitions.hex_85.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalUnitarySplitDenominatorStatement
import Definitions.hex_6e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryCongruentLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.Move
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnRep.Move.unimod_move (γ : GL (Fin n) E) (hγ : IsUnE (IsCMField.complexConj E) 1 γ.1) (Λ Λ' : GenLat E n)
    (h : ∀ v, v ∈ Λ.La ↔ γ.1 *ᵥ v ∈ Λ'.La) (hU : Λ.Unimod) : Λ'.Unimod := by sorry
