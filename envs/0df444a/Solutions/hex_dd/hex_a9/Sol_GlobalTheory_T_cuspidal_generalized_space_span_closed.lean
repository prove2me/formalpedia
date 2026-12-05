-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_generalized_space_span_closed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:12:51.121874+00:00
-- url     : https://prove2.me/submissions/1ce00f2a-91d6-4405-b406-b826130bb7d7

import Mathlib
import Definitions.hex_b7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalGeneralizedSpaceSpanClosed
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_0c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalGeneralizedSpaceSpanClosedStatement
import Theorems.hex_3f.hex_e1.Thm_GlobalTheory_CompanionTheory_CuspSubspace_mem_of_mem_span_cuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))) (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Kinf E a) W) (J : Set (Module.End ℂ (Sm E a))), ∀ φ ∈ Submodule.span ℂ {φ : Sm E a | φ ∈ genSpace L ρ J ∧ IsCuspidal φ.1}, φ ∈ genSpace L ρ J ∧ IsCuspidal φ.1 := by
  first | exact @GlobalTheory.CompanionTheory.CuspSubspace.mem_of_mem_span_cuspForms | exact GlobalTheory.CompanionTheory.CuspSubspace.mem_of_mem_span_cuspForms | (intros; apply GlobalTheory.CompanionTheory.CuspSubspace.mem_of_mem_span_cuspForms <;> assumption)
