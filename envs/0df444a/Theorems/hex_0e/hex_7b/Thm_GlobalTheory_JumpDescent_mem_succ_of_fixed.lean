-- Prove2me | Theorems.hex_0e.hex_7b.Thm_GlobalTheory_JumpDescent_mem_succ_of_fixed
-- name    : GlobalTheory.JumpDescent.mem_succ_of_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:57:03.219674+00:00
-- url     : https://prove2.me/theorems/0e7bd15f-a2c7-50ed-8ab5-2e0d37975556
-- title:
--   Jump Descent: mem succ of fixed
-- statement:
--   The Jump Descent construction uses the mem succ of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescent.lean#L148-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescent.lean#L148-L209

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.JumpDescent.mem_succ_of_fixed {K K' : FinExt l} (h : K.1 ≤ K'.1) (ρ : Representation LL ↥(GK K) V)
    (u : ℤ)
    (hfix : ∀ y ∈ FilV (P.PD K) (LL := LL) (V := V) u, y ∈ DdR (P.PD K) ρ →
      y ∈ FilV (P.PD K) (LL := LL) (V := V) (u + 1))
    (x : V ⊗[ℚ_[l]] P.R.BdR) (hx : x ∈ FilV (P.PD K) (LL := LL) (V := V) u)
    (hxH : x ∈ DdR (P.PD K') (ρ.comp (Subgroup.inclusion (GK_le h)))) :
    x ∈ FilV (P.PD K) (LL := LL) (V := V) (u + 1) := by sorry
