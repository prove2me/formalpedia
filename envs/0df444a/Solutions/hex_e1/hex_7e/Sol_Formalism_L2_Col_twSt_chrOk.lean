-- Prove2me | solution 1 for Formalism.L2.Col.twSt_chrOk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:01:19.500484+00:00
-- url     : https://prove2.me/submissions/f4902924-91ba-44d0-bccb-e86da261711a

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_92.hex_b6.Thm_Formalism_L2_Col_twSt_cand
import Theorems.hex_c6.hex_8a.Thm_Formalism_L2_Col_twSt_of_twNormAt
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hN : ∀ i, i < m2 → TwNormAt (Ch := Ch) (cst := cst) (twSt Ch sel mu cst m2 i)) (hC : TwChrQ Ch sel mu cst m2) :
    ∀ (j : ℕ) (b : (twSt Ch sel mu cst m2 j).β) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs → TwDegOne X P.1 → j ≠ 0 →
      TwChrOk Ch sel mu cst j P ((twSt Ch sel mu cst m2 j).h b P)
  | 0, _, _, _, _, h0 => absurd rfl h0
  | i + 1, b, P, hP, hd, _ => by
      by_cases h1 : i + 1 ≤ m2
      · obtain ⟨hb, hnf, ⟨al, hal⟩, hint⟩ := twSt_cand h1 (hN i (by omega)) b P hP
        have hs := twSt_of_twNormAt hN i (by omega) al P hP
        exact hC.1 i (by omega) P hP hd _ _ hs.1 hs.2 hb hnf hint hal
      · revert b
        by_cases h2 : i + 1 = m2 + 1
        · rw [show twSt Ch sel mu cst m2 (i + 1) = twUnitSt _ (i + 1) by rw [twSt, if_neg h1, if_pos h2]]
          intro _
          obtain rfl : i = m2 := by omega
          exact hC.2 P hP hd
        · rw [show twSt Ch sel mu cst m2 (i + 1) = twEmptySt _ (i + 1) by rw [twSt, if_neg h1, if_neg h2]]
          intro b; exact b.elim
end Formalism.L2.Col
