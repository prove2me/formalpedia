-- Prove2me | Theorems.hex_24.hex_c1.Thm_GlobalTheory_IntTerm_Term_inS_iff_of_carries
-- name    : GlobalTheory.IntTerm.Term.inS_iff_of_carries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:19:37.1496+00:00
-- url     : https://prove2.me/theorems/24c11e51-39c7-562a-ae60-b20eb7235be2
-- title:
--   Term: in S iff of carries
-- statement:
--   The Term construction uses the in S iff of carries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L326-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L326-L328

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
open GlobalTheory.IntTerm.Term
variable (t : Term σ J T' g P)
variable {t}
variable (t)

theorem GlobalTheory.IntTerm.Term.inS_iff_of_carries (hJ : IsUnit J.det) (hP : IsFrame σ J T P) {c' : Col σ J P}
    {γ : Matrix (Fin n) (Fin n) E} (h : t.Carries c' γ) : t.inS ↔ InS σ J P γ := by sorry
