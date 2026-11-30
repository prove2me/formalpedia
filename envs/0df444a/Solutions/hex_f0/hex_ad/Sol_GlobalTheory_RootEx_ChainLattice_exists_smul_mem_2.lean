-- Prove2me | solution 2 for GlobalTheory.RootEx.ChainLattice.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T21:19:35.406464+00:00
-- url     : https://prove2.me/submissions/d503e63f-db8c-4e9a-ac0f-c5a3b78863ad

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_0e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Imports
import Definitions.hex_e0.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsAlt
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeChainLatAndComap
import Theorems.hex_e7.hex_20.Thm_GlobalTheory_LemmaTwoFortyThirteen_main
import Theorems.hex_11.hex_f3.Thm_GlobalTheory_SmulMemOfMemSpan_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms GlobalTheory.RootEx.UnfoldShape
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.ChainLattice
namespace GlobalTheory.RootEx.ChainLattice
theorem _root_.solution {R K V : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (M : Submodule R V) {v : V} (hv : v ∈ Submodule.span K (M : Set V)) :
    ∃ a : R, a ≠ 0 ∧ a • v ∈ M := by
  first
  | (rename_i h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11; revert R K V h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 M v hv; exact @_root_.GlobalTheory.SmulMemOfMemSpan.main)
  | exact @_root_.GlobalTheory.SmulMemOfMemSpan.main
  | exact _root_.GlobalTheory.SmulMemOfMemSpan.main
  | (apply _root_.GlobalTheory.SmulMemOfMemSpan.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.SmulMemOfMemSpan.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.SmulMemOfMemSpan.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.SmulMemOfMemSpan.main ..)
end GlobalTheory.RootEx.ChainLattice
