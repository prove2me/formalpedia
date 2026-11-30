-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.continuous_inv_upperIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:21:18.866593+00:00
-- url     : https://prove2.me/submissions/beb14ca9-e8e2-464d-b7d8-e4d3448f7bb7

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_9e.hex_a4.Thm_GlobalTheory_Amp_USplit_continuous_upperIn
import Theorems.hex_30.hex_8d.Thm_GlobalTheory_Amp_USplit_upper_diag
import Theorems.hex_cd.hex_7e.Thm_GlobalTheory_Amp_USplit_upper_of_gt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
private lemma det_upperIn_eq_one (β : Fin r → ℕ) (x : UTin β → ℂ) : (upperIn β x).det = 1 := by
  unfold upperIn
  have hb : (upper fun p : UT r => if h : β p.1.1 = β p.1.2 then x ⟨p, h⟩ else 0).BlockTriangular id :=
    fun a b hab => upper_of_gt _ hab
  rw [Matrix.det_of_upperTriangular hb]
  exact Finset.prod_eq_one fun a _ => upper_diag _ a
section
variable (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))
end
end GlobalTheory.Amp.RConj
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution (β : Fin r → ℕ) : Continuous fun x : UTin β → ℂ => (upperIn β x)⁻¹ := by
  have hfun : (fun x : UTin β → ℂ => (upperIn β x)⁻¹) = fun x => (upperIn β x).adjugate := by
    funext x
    rw [Matrix.inv_def, det_upperIn_eq_one, Ring.inverse_one, one_smul]
  rw [hfun]
  exact (continuous_upperIn β).matrix_adjugate
end GlobalTheory.Amp.RConj
