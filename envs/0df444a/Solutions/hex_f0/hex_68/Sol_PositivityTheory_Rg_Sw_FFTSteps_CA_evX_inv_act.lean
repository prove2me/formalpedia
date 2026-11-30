-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.evX_inv_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:07:19.077131+00:00
-- url     : https://prove2.me/submissions/0a03a3c7-4d1f-499b-a53b-4f71ebf9e9f2

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_11.hex_1f.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_Qp_act
import Theorems.hex_60.hex_e2.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
variable (ε : Fin m → Bool)
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution {w : Matrix (Fin m) (Fin m) ℂ} (hw : w ∈ Formalism.REAL.Kset ε) {R : PX m n}
    (hR : R ∈ Algebra.adjoin ℂ (Set.range fun ij : Fin n × Fin n => (Qp ε ij.1 ij.2 : PX m n))) (x : Fin m → Fin n → ℂ) :
    evX R (act w x) = evX R x := by
  let S : Subalgebra ℂ (PX m n) :=
    { carrier := {R | ∀ x, evX R (act w x) = evX R x}
      mul_mem' := fun {a b} ha hb x => by simp only [evX_eq, map_mul] at *; rw [ha, hb]
      add_mem' := fun {a b} ha hb x => by simp only [evX_eq, map_add] at *; rw [ha, hb]
      algebraMap_mem' := fun c x => by simp [evX_eq, algebraMap_eq] }
  have hle : Algebra.adjoin ℂ (Set.range fun ij : Fin n × Fin n => (Qp ε ij.1 ij.2 : PX m n)) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨ij, rfl⟩ x
    exact evX_Qp_act ε hw ij.1 ij.2 x
  exact hle hR x
end PositivityTheory.Rg.Sw.FFTSteps.CA
