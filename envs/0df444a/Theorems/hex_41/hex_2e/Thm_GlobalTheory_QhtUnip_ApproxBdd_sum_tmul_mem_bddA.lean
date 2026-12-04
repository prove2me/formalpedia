-- Prove2me | Theorems.hex_41.hex_2e.Thm_GlobalTheory_QhtUnip_ApproxBdd_sum_tmul_mem_bddA
-- name    : GlobalTheory.QhtUnip.ApproxBdd.sum_tmul_mem_bddA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:05:08.151767+00:00
-- url     : https://prove2.me/theorems/412e49f0-b2a9-5ca4-8cdf-e36220e833da
-- title:
--   Approx Bdd: sum tmul mem bdd A
-- statement:
--   The Approx Bdd construction uses the sum tmul mem bdd A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedAdelesModGlobalElements.lean#L29-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedAdelesModGlobalElements.lean#L29-L56

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_fe.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesModGlobalElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.ApproxBdd
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.QhtUnip.ApproxBdd.sum_tmul_mem_bddA {n : ℕ} (b : Fin n → E) (hb : ∀ i, IsIntegral ℤ (b i)) (C : Set (Ainf F)) (R : ℝ≥0)
    (hR : ∀ x ∈ C, ∀ w : InfinitePlace F, ‖x w‖₊ ≤ R) (d : Fin n → AF F)
    (hd : ∀ i, (d i).1 ∈ C ∧ (d i).2 ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F) :
    (∑ i, d i ⊗ₜ[F] b i : AE F E) ∈ bddA E (∅ : Finset (Pl F)) (R * ∑ i, ∑ τ : E →+* ℂ, ‖τ (b i)‖₊) := by sorry
