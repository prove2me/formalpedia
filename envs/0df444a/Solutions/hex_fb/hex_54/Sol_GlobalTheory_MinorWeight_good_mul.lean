-- Prove2me | solution 1 for GlobalTheory.MinorWeight.good_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:23:52.004641+00:00
-- url     : https://prove2.me/submissions/ff3ac695-fafa-4c96-9f21-2a7a26be0aa7

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Theorems.hex_d1.hex_1f.Thm_GlobalTheory_MinorWeight_Filt_mul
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
theorem solution {τ : D.what₂.Tau} {p : ℕ} {P Q : MvPolynomial (FVar D m n) ℂ} (h : ∃ e, Good τ p P e)
    (h' : ∃ e, Good τ p Q e) : ∃ e, Good τ p (P * Q) e := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  refine ⟨e + e', fun c l hc hl => ?_, fun c hc hb => ?_⟩
  · rw [map_mul, h1 c l hc hl, h1' c l hc hl, smul_mul_smul_comm]
    simp [pow_add, Finset.prod_mul_distrib]
  · rw [map_mul]
    simpa [mul_add, Finset.sum_add_distrib] using (h2 c hc hb).mul (h2' c hc hb)
