-- Prove2me | solution 1 for Formalism.L2.Col.twAn_xiSupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:42.767568+00:00
-- url     : https://prove2.me/submissions/ea7d7faa-ed52-4831-bbb5-abd47adb30a3

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_85.hex_0f.Thm_Formalism_L2_Col_integral_of_firstUnfolding_ne_zero
import Theorems.hex_d4.hex_5b.Thm_Formalism_L2_Col_twAn_omPhi_supp
import Theorems.hex_e4.hex_7a.Thm_Formalism_L2_Col_twAn_qpow_mul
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
theorem _root_.solution {m2 : ℕ} (hA : ∀ i, i < m2 → i + 1 ≤ cst.A) :
    ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ (hal : AutY X R i) (hbe : AutY X R (i + 1)),
      TwBdd (Pr := Pr) i P.1 hal → TwBdd (Pr := Pr) (i + 1) P.1 hbe → ∀ x : HomE X.E (R.N i) (R.N (i + 1)),
        XiAt Ch sel mu cst i P hal hbe x ≠ 0 → ∀ s l, IntAt P.1 ((qOf P.1 : X.E) ^ cst.A * x (Pi.single s 1) l) := by
  intro i hi P hP hal hbe hba hbb x h s l
  unfold XiAt at h
  have h1 := right_ne_zero_of_mul h
  unfold E1at at h1
  have h2 := integral_of_firstUnfolding_ne_zero (omPhi Ch sel mu cst i P hal hbe) (i + 1) (qOf P.1 : X.E)
    (fun y hy s l => twAn_omPhi_supp P hP hal hbe hba hbb y hy s l) _ _ _ x h1 s l
  exact twAn_qpow_mul (hA i hi) h2
end Formalism.L2.Col
