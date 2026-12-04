-- Prove2me | solution 1 for Formalism.L2.Col.psiAt_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:33:07.52114+00:00
-- url     : https://prove2.me/submissions/aa3ff5bd-1f21-4445-9258-d7f3d75a5ae0

import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Theorems.hex_03.hex_3b.Thm_Formalism_L2_Col_phiGS_col
import Theorems.hex_d1.hex_d0.Thm_Formalism_L2_Col_symEntB_join_col
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_5d.hex_3d.Thm_Formalism_L2_Col_ciOm_one
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos
import Theorems.hex_61.hex_d5.Thm_Formalism_L2_Ker_xqQ_mem
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (hc' : cOf R m2 = 1) (hc : cOf R (m2 + 1) = 0) (hs : cst.sharp = true) (P : rowSG Pr sel mu)
    (hP : P.1 ∈ Pr.vGs) (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1)))
    (h : PsiAt Ch sel mu cst m2 P 1 x₀ y' ≠ 0) (i : Fin (R.N (m2 + 1))) :
    IntAt P.1 ((qOf P.1 : X.E) * y' i) ∧ redP P.1 ((qOf P.1 : X.E) * y' i) = if i.1 = R.k then 1 else 0 := by
  classical
  unfold PsiAt omPhi at h
  rw [ciOm_one] at h
  have h' := right_ne_zero_of_mul h
  unfold PhiAt at h'
  rw [if_pos hP, if_pos hs] at h'
  have hkr : R.k < R.r := by
    have := R.two_le_m
    unfold Ranks.r
    omega
  have hi : i.1 < R.N (m2 + 1) + cOf R (m2 + 1) := Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)
  have hq0 : ((qOf P.1 : ℕ) : X.E) ≠ 0 := Nat.cast_ne_zero.2 (qOf_pos P.1).ne'
  have a := phiGS_col (xqQ_mem P.1) hq0 _ _ hkr _ h' hi
  rw [symEntB_join_col _ hc' hc x₀ y' i.2] at a
  exact a
end Formalism.L2.Col
