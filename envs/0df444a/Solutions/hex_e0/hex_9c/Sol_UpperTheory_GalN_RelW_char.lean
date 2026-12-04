-- Prove2me | solution 1 for UpperTheory.GalN.RelW.char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:03:19.884184+00:00
-- url     : https://prove2.me/submissions/db6536aa-ac5c-4a3f-95c1-4c3211088952

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Theorems.hex_76.hex_a9.Thm_UpperTheory_GalN_RelA_char
import Theorems.hex_3f.hex_94.Thm_UpperTheory_GalN_Spl_char
import Theorems.hex_8f.hex_5c.Thm_UpperTheory_GalN_exists_inv_unr
import Theorems.hex_61.hex_ac.Thm_UpperTheory_Lit_Car_RelA_char
import Theorems.hex_15.hex_e0.Thm_UpperTheory_Lit_Car_inePol_char_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalN
namespace RelW
theorem _root_.solution (hLP : TieLP N A) {w : PlE H} {x y : A.LP w} (h : RelW N A x y) (k : A.LP w) (hk : A.lpDim k = 1)
    (hu : A.unr k) : RelW N A (A.lpChar x k) (A.lpChar y k) := by
  refine ⟨by rw [A.lpDim_char _ _ hk, A.lpDim_char _ _ hk, h.dim],
    fun σ hσ => by rw [inePol_char_unr hLP _ _ hk hu σ hσ, inePol_char_unr hLP _ _ hk hu σ hσ, h.ine σ hσ],
    fun m => by rw [h.n0 ((A.monomial_char_iff _ _ hk).1 m)], fun u c t γ hγ hm hs => ?_⟩
  obtain ⟨k', hk', hu', e1, e2⟩ := exists_inv_unr k hk hu
  have e : ∀ z : A.LP w, A.lpSum (A.lpChar z k) u = A.lpChar (A.lpSum z (A.lpChar u k')) k := fun z => by
    rw [(hLP w z _ k k 0 hk hk).1, (hLP w u u k' k 0 hk' hk).2.2.2.1, e2, (hLP w u u k' k 0 hk' hk).2.2.2.2.1]
  rw [e] at hm hs ⊢
  rw [inePol_char_unr hLP _ _ hk hu γ hγ] at hm
  have hs' := hs.char hLP k' hk' hu'
  rw [(hLP w _ u k k' 0 hk hk').2.2.2.1, e1, (hLP w _ u k k' 0 hk hk').2.2.2.2.1] at hs'
  exact (h.spl _ c t γ hγ hm hs').char hLP k hk hu
end RelW
end UpperTheory.GalN
