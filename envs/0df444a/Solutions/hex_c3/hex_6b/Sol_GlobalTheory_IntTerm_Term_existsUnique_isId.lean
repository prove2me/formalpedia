-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.existsUnique_isId
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:21.551218+00:00
-- url     : https://prove2.me/submissions/3710ec9a-16a3-482a-8b04-b1ee22c139ed

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_1e.hex_1c.Thm_GlobalTheory_IntTerm_tower_admissible_self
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
theorem solution (hP : IsFrame σ J T P) (c : Col σ J P) :
    ∃! t : Term σ J T g P, t.col = c ∧ t.isId := by
  exact ⟨mk c P (tower_admissible_self ⟨hP, c.lat_mem.2⟩), ⟨rfl, _, rfl⟩, fun t ⟨e, h, k⟩ => by subst e; exact k⟩
