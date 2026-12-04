-- Prove2me | Theorems.hex_43.hex_5d.Thm_GlobalTheory_UnitarySmVec_word_comb
-- name    : GlobalTheory.UnitarySmVec.word_comb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:34.168034+00:00
-- url     : https://prove2.me/theorems/435d6618-fecb-5129-886a-1deb439ca3f8
-- title:
--   Unitary Sm Vec: word comb
-- statement:
--   The Unitary Sm Vec construction uses the word comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorsSubspaceStableSobolevFormDeriv.lean#L276-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorsSubspaceStableSobolevFormDeriv.lean#L276-L290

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

theorem GlobalTheory.UnitarySmVec.word_comb (hu : IsUnit Hm.det) (hσ : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ) (a : ℂ) {x y z : H}
    (hx : SmoothVec (lieH Hm) σ x) (hy : SmoothVec (lieH Hm) σ y) (hz : SmoothVec (lieH Hm) σ z) :
    ∀ l : List (Mt n), (∀ X ∈ l, X ∈ lieH Hm) →
      l.foldr (dRep σ) (a • (x - y) - z) = a • (l.foldr (dRep σ) x - l.foldr (dRep σ) y) - l.foldr (dRep σ) z
  := by sorry
