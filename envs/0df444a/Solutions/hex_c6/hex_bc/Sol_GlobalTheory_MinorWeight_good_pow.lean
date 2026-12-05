-- Prove2me | solution 1 for GlobalTheory.MinorWeight.good_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:26:26.779392+00:00
-- url     : https://prove2.me/submissions/8adfad8d-47da-41eb-8a16-d03182342721

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Theorems.hex_0c.hex_9a.Thm_GlobalTheory_MinorWeight_Filt_zero
import Theorems.hex_fb.hex_54.Thm_GlobalTheory_MinorWeight_good_mul
import Theorems.hex_aa.hex_46.Thm_GlobalTheory_MinorWeight_good_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
theorem solution {τ : D.what₂.Tau} {p : ℕ} {P : MvPolynomial (FVar D m n) ℂ} (h : ∃ e, Good τ p P e) (k : ℕ) :
    ∃ e, Good τ p (P ^ k) e := by
  induction k with
  | zero => simpa using good_one τ p
  | succ k ih => rw [pow_succ]; exact good_mul ih h
