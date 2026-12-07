-- Prove2me | Theorems.hex_0c.hex_df.Thm_GlobalTheory_T_definiteVertexClasses_card_le_principalCongruence
-- name    : GlobalTheory.T.definiteVertexClasses_card_le_principalCongruence
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:05:24.405921+00:00
-- url     : https://prove2.me/theorems/0cdfbeba-d959-5cf1-904a-b316acbbe3bb
-- title:
--   T: definite Vertex Classes card le principal Congruence
-- statement:
--   The T construction uses the definite Vertex Classes card le principal Congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteVertexClassesCardLePrincipalCongruenceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteVertexClassesCardLePrincipalCongruenceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteVertexClassesCardLePrincipalCongruence
import Definitions.hex_43.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HBdNonneg
import Definitions.hex_c7.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteVertexClassesCardLePrincipalCongruenceStatement
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.definiteVertexClasses_card_le_principalCongruence : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) {U : Set T}, Std G U → ∀ X : Node, DefNode D.R.m X → ∀ 𝔪 : Ideal (𝓞 D.host.E), 𝔪 ≠ ⊥ → ∀ K : Subgroup (GL (Fin (G.V X).rank) (Lev.EAf D)), congLev D.sp.cm (G.V X).gram (G.Λ X) 𝔪 ≤ K → (Nat.card (FinCl (G.V X) K) : ℝ) ≤ hBd D (G.V X).rank * (Ideal.absNorm 𝔪 : ℝ) ^ ((G.V X).rank ^ 2) := by sorry
