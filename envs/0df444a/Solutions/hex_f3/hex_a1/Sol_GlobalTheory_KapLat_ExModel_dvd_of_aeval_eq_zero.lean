-- Prove2me | solution 1 for GlobalTheory.KapLat.ExModel.dvd_of_aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:36:13.387223+00:00
-- url     : https://prove2.me/submissions/1f0a9ece-3c07-4282-aab9-6c3f1630f4ca

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_e7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReducedFreeAlgebraTraceFormPerfect
import Definitions.hex_a5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianMultiplicationModelNonsplit
import Theorems.hex_07.hex_49.Thm_GlobalTheory_KapLat_ExModel_aeval_eq_sum_fin
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
open GlobalTheory GlobalTheory.KapLat GlobalTheory.KapLat.ExModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {K : GlobalTheory.UnitLemma.UQ} {B : GlobalTheory.UnitLemma.InvAlg K} {n : ℕ}
variable {u : B.A} {Q' : K.E[X]}
namespace GlobalTheory.KapLat.ExModel
theorem _root_.solution (hli : LinearIndependent K.E (fun i : Fin n => u ^ (i : ℕ)))
    (hQm : Q'.Monic) (hdeg : Q'.natDegree = n) (hroot : aeval u Q' = 0) (p : K.E[X])
    (hp : aeval u p = 0) : Q' ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd hQm]
  have hr : (p %ₘ Q').degree < n :=
    (degree_modByMonic_lt p hQm).trans_eq (by rw [degree_eq_natDegree hQm.ne_zero, hdeg])
  have h0 : ∑ i : Fin n, (p %ₘ Q').coeff i • u ^ (i : ℕ) = 0 := by
    rw [← aeval_eq_sum_fin u _ hr, aeval_modByMonic_eq_self_of_root hroot, hp]
  have hc := Fintype.linearIndependent_iff.mp hli _ h0
  ext k
  rw [coeff_zero]
  by_cases hk : k < n
  · exact hc ⟨k, hk⟩
  · exact coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast not_lt.mp hk))
end GlobalTheory.KapLat.ExModel
