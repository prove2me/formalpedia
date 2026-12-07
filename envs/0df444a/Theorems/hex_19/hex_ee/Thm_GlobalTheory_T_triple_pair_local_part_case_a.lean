-- Prove2me | Theorems.hex_19.hex_ee.Thm_GlobalTheory_T_triple_pair_local_part_case_a
-- name    : GlobalTheory.T.triple_pair_local_part_case_a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:14:44.832576+00:00
-- url     : https://prove2.me/theorems/19ee86bf-629a-5d96-a70d-5fa847e99efd
-- title:
--   T: triple pair local part case a
-- statement:
--   The T construction uses the triple pair local part case a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairLocalPartCaseAStatement.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairLocalPartCaseAStatement.lean#L11-L19

import Mathlib
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairLocalPartCaseA
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairLocalPartCaseAStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.triple_pair_local_part_case_a : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ ei ev, GlobalTheory.ThK.LemF.IsLocPart G.M G₁.M e ei ev →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F), ∀ ψ ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → Fv F v),
      ∃ Gh : (Fv F v ⊗[F] E) → ((Fin b × Fin (b + a') → Fv F v) → ℂ), IsLocallyConstant Gh ∧
        (∃ C : Set (Fv F v ⊗[F] E), IsCompact C ∧ ∀ x ∉ C, Gh x = 0) ∧
        ∀ l ∈ idelesAt E (evFin F v), ev v (locOp v (G.M.co.rho B.ψ (partFin v (shiftA H H' l))) ψ) =
          Gh ((GlobalTheory.Doubling.unitFin F E v l : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) := by sorry
