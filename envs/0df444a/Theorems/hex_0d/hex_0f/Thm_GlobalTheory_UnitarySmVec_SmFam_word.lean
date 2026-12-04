-- Prove2me | Theorems.hex_0d.hex_0f.Thm_GlobalTheory_UnitarySmVec_SmFam_word
-- name    : GlobalTheory.UnitarySmVec.SmFam.word
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:58:02.42305+00:00
-- url     : https://prove2.me/theorems/0d0f061e-975b-5d90-a9f8-313d15e1e8fd
-- title:
--   Sm Fam: word
-- statement:
--   The Sm Fam construction uses the word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorsSubspaceStableSobolevFormDeriv.lean#L257-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorsSubspaceStableSobolevFormDeriv.lean#L257-L266

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitarySmVec
open Filter Topology
variable {n : ℕ} {Hm : Mt n} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mt n → (H →L[ℂ] H)}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem GlobalTheory.UnitarySmVec.SmFam.word (hu : IsUnit Hm.det) (hσ : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ) {c : ℝ → H} (hc : SmFam Hm σ c) :
    ∀ l : List (Mt n), (∀ X ∈ l, X ∈ lieH Hm) → SmFam Hm σ (fun t => l.foldr (Formalism.L2.Theta.dRep σ) (c t)) ∧
      _root_.deriv (fun t => l.foldr (Formalism.L2.Theta.dRep σ) (c t)) 0 = l.foldr (Formalism.L2.Theta.dRep σ) (_root_.deriv c 0)
  := by sorry
