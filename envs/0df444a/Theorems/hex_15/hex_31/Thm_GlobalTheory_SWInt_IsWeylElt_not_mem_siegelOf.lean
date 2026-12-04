-- Prove2me | Theorems.hex_15.hex_31.Thm_GlobalTheory_SWInt_IsWeylElt_not_mem_siegelOf
-- name    : GlobalTheory.SWInt.IsWeylElt.not_mem_siegelOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:22.7706+00:00
-- url     : https://prove2.me/theorems/1531259b-f356-5401-a4cc-8c812ced44b4
-- title:
--   Is Weyl Elt: not mem siegel Of
-- statement:
--   The Is Weyl Elt construction uses the not mem siegel Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsotropicComplGram.lean#L87-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsotropicComplGram.lean#L87-L101

import Mathlib
import Definitions.hex_61.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRangeOfSteps
import Definitions.hex_89.hex_7f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GramOfIsWittBasis_5c6d7892aa1717e7
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsotropicComplGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWInt
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n m : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {σ}
variable {T : GL (Fin (n + n)) E} {w w' : UA σ J₂}
omit [NumberField E]

theorem GlobalTheory.SWInt.IsWeylElt.not_mem_siegelOf (h : IsWeylElt σ T w) {J : Matrix (Fin n) (Fin n) E} {l : E} (hT : IsWittBasis σ J l T)
    (hn : 1 ≤ n) : w ∉ siegelOf finSumFinEquiv (UG (cA σ) (incM F J₂)).subtype := by sorry
