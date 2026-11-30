-- Prove2me | solution 1 for GlobalTheory.T.adelic_tuple_compact_sets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:14:28.246134+00:00
-- url     : https://prove2.me/submissions/1988e27a-12b1-40a1-a190-6ab8aea4bb59

import Mathlib
import Definitions.hex_8e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSets
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_2f.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSetsStatement
import Theorems.hex_b9.hex_6a.Thm_GlobalTheory_CompanionTheory_SW_Cpt_compact_tuples


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (n M : ℕ), (∀ (N : ℕ) (r : ℝ), 0 < N → IsCompact {X : (Fin n → Fin M → AF F ⊗[F] E) | (∀ v, (fun a i => (N : Fv F v ⊗[F] E) * projV v (projFin X) a i) ∈ latV b v) ∧ sizeTup b (projInf X) ≤ r}) ∧ ∀ K : Set (Fin n → Fin M → AF F ⊗[F] E), IsCompact K → ∃ (N : ℕ) (r : ℝ), 0 < N ∧ 0 < r ∧ ∀ X ∈ K, (∀ v, (fun a i => (N : Fv F v ⊗[F] E) * projV v (projFin X) a i) ∈ latV b v) ∧ sizeTup b (projInf X) ≤ r := by
  first | exact @GlobalTheory.CompanionTheory.SW.Cpt.compact_tuples | exact GlobalTheory.CompanionTheory.SW.Cpt.compact_tuples | (intros; apply GlobalTheory.CompanionTheory.SW.Cpt.compact_tuples <;> assumption)
end _root_.GlobalTheory.T
