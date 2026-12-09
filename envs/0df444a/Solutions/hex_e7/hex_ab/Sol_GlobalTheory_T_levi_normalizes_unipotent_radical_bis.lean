-- Prove2me | solution 1 for GlobalTheory.T.levi_normalizes_unipotent_radical_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:39:33.696001+00:00
-- url     : https://prove2.me/submissions/74c12cd3-8782-4ded-bd4f-d0cbadd4774f

import Mathlib
import Definitions.hex_60.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalBis
import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_4c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalBisStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_0f.hex_d9.Thm_GlobalTheory_ResLine_LeviFacts_levi_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.StdPar GlobalTheory.ResLine
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → (∀ m ∈ levi σ J X Y {0}, ∀ u ∈ unipRad σ J (col X), m * u * m⁻¹ ∈ unipRad σ J (col X)) ∧ (∀ g ∈ unipRad σ J (col X), g ∈ levi σ J X Y {0} → g = 1) ∧ (∀ γ ∈ ratPts σ J, γ ∈ levi σ J X Y {0} → γ ∈ leviOne σ J X Y {0}) ∧ (∀ u ∈ unipRad σ J (col X), Scales σ J (col X) u 1) ∧ (∀ m ∈ leviOne σ J X Y {0}, ∃ l, Scales σ J (col X) m l ∧ absE F E l = 1) ∧ ∀ γ ∈ ratPts σ J, ∀ l, Scales σ J (col X) γ l → absE F E l = 1 := by
  first | exact @GlobalTheory.ResLine.LeviFacts.levi_facts | exact GlobalTheory.ResLine.LeviFacts.levi_facts | (intros; apply GlobalTheory.ResLine.LeviFacts.levi_facts <;> assumption)
end _root_.GlobalTheory.T
