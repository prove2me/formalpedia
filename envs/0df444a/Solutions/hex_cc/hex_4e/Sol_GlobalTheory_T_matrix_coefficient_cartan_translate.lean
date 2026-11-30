-- Prove2me | solution 1 for GlobalTheory.T.matrix_coefficient_cartan_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:06:44.572476+00:00
-- url     : https://prove2.me/submissions/34c6528b-9d16-459d-b231-530e26beacc4

import Mathlib
import Definitions.hex_d5.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientCartanTranslate
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_3a.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientCartanTranslateStatement
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_CompanionTheory_CongruenceCoef_coef_const_translated_double_coset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), ∀ (m : ℕ) (v : V), v ∈ fixed π (Zls.Km k N m) → ∀ l : Module.Dual ℂ V, (∀ x ∈ Zls.Km k N m, l ∘ₗ π x = l) → ∀ (p1 p2 : GL (Fin N) k), p1 ∈ KO k (Fin N) → p2 ∈ KO k (Fin N) → (π p2 v ∈ fixed π (Zls.Km k N m)) ∧ (∀ x ∈ Zls.Km k N m, (l ∘ₗ π p1) ∘ₗ π x = l ∘ₗ π p1) ∧ ∀ (D : GL (Fin N) k), ∀ x ∈ Zls.Km k N m, ∀ y ∈ Zls.Km k N m, l (π (p1 * x * D * y * p2) v) = (l ∘ₗ π p1) (π D (π p2 v)) := by
  first | exact @GlobalTheory.CompanionTheory.CongruenceCoef.coef_const_translated_double_coset | exact GlobalTheory.CompanionTheory.CongruenceCoef.coef_const_translated_double_coset | (intros; apply GlobalTheory.CompanionTheory.CongruenceCoef.coef_const_translated_double_coset <;> assumption)
end _root_.GlobalTheory.T
