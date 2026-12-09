-- Prove2me | solution 1 for Formalism.L2.Col.twAn_omPhi_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:12.792542+00:00
-- url     : https://prove2.me/submissions/4e1c5126-9bd0-416e-8226-051ef2c21d82

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_b1.hex_c9.Thm_Formalism_L2_Col_twAn_single_int
import Theorems.hex_60.hex_f1.Thm_Formalism_L2_Col_twAn_intMap_of_entries
import Theorems.hex_a6.hex_81.Thm_Formalism_L2_Col_twAn_phiQ_int
import Theorems.hex_a3.hex_df.Thm_Formalism_L2_Col_twAn_bdd_inv
import Theorems.hex_d6.hex_b8.Thm_Formalism_L2_Col_twAn_bdd_q
import Theorems.hex_67.hex_2e.Thm_Formalism_L2_Col_twAn_k_le
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {i : ℕ} (P : rowSG Pr sel mu) (hP : P.1 ∉ Pr.vGs) (hal : AutY X R i) (hbe : AutY X R (i + 1))
    (hba : TwBdd (Pr := Pr) i P.1 hal) (hbb : TwBdd (Pr := Pr) (i + 1) P.1 hbe) (y : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)))
    (h : omPhi Ch sel mu cst i P hal hbe y ≠ 0) (s : Fin (R.N i + cOf R i)) (l : Fin (R.N (i + 1) + cOf R (i + 1))) :
    IntAt P.1 ((qOf P.1 : X.E) ^ (i + 1) * y (Pi.single s 1) l) := by
  unfold omPhi Loc.om at h
  have h1 := right_ne_zero_of_mul h
  unfold PhiAt at h1
  rw [if_neg hP] at h1
  have hz := twAn_intMap_of_entries _ (twAn_phiQ_int (qOf P.1) _ (twAn_k_le i) (twAn_k_le (i + 1)) _ h1)
  have hw := twAn_bdd_inv hP hba (Pi.single s 1) (fun l => twAn_single_int s l)
  have h2 := twAn_bdd_q hP hbb _ (hz _ hw) l
  have e : hbe ((hbe.symm.toLinearMap ∘ₗ y ∘ₗ hal.toLinearMap) ((hal⁻¹ : AutY X R i) (Pi.single s 1))) = y (Pi.single s 1) := by
    show hbe (hbe.symm (y (hal (hal.symm (Pi.single s 1))))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have e' : hbe ((hbe.symm.toLinearMap ∘ₗ y ∘ₗ hal.toLinearMap) ((hal⁻¹ : AutY X R i).toLinearMap (Pi.single s 1))) =
      y (Pi.single s 1) := e
  rw [e'] at h2
  exact h2
end Formalism.L2.Col
