-- Prove2me | solution 1 for GlobalTheory.SUWt.pi_dgm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:34:19.913446+00:00
-- url     : https://prove2.me/submissions/ab510da8-7590-4889-95e6-b1a1c8df669c

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
import Theorems.hex_ba.hex_c8.Thm_GlobalTheory_SUWt_KS_sub_SUset
import Theorems.hex_c7.hex_94.Thm_GlobalTheory_SUWt_dgm_mem_KS
import Theorems.hex_1a.hex_b6.Thm_GlobalTheory_SUWt_dgm_split
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_SUWt_norm_exp_I

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {m : ℤ} {π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SUWt
theorem _root_.solution (he : Ext ε m π' π) (θ : Fin n → ℝ) (t : ℝ) (h : ∑ a, (θ a - t) = 0) :
    π (dgm θ) = Complex.exp (((t * m : ℝ) : ℂ) * Complex.I) • π' (dgm fun a => θ a - t) := by
  rw [dgm_split θ t, he _ (norm_exp_I t) _ (KS_sub_SUset ε (dgm_mem_KS ε _ h)), ← Complex.exp_int_mul]
  congr 2
  push_cast; ring
end GlobalTheory.SUWt
