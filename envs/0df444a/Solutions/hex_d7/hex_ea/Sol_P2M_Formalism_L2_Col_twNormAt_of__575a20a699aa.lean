-- Prove2me | solution 1 for P2M_Formalism_L2_Col_twNormAt_of__575a20a699aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:39:42.47135+00:00
-- url     : https://prove2.me/submissions/086dd666-942a-444a-87f0-aa919b2ff0af

import Definitions.hex_c2.hex_43.Def_Formalism_LocalToGlobal_Columns_ChainTwL
import Definitions.hex_7c.hex_3f.Def_Formalism_LocalToGlobal_Columns_ChainOneOkF
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
open Classical
variable {Ch sel mu cst}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (hN : TwNormDC Ch sel mu cst m2) (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1) {i : ℕ} (hi : i < m2)
    (hsrc : ∀ (al : (twSt Ch sel mu cst m2 i).β) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
      TwBdd (Pr := Pr) i P.1 ((twSt Ch sel mu cst m2 i).h al P) ∧ TwNF (Pr := Pr) i P.1 ((twSt Ch sel mu cst m2 i).h al P)) :
    TwNormAt (Ch := Ch) (cst := cst) (twSt Ch sel mu cst m2 i) := by
  intro P D hD
  obtain ⟨h, hhD, hb, al, hal⟩ := hD
  have hP := (Finset.mem_sdiff.1 P.2).2
  obtain ⟨h', hs, hb', hnf, hint, hal'⟩ := hN i hi (twRow P) hP (hd (twRow P) hP) _ h (hsrc al (twRow P) hP).1 (hsrc al (twRow P) hP).2 hb hal
  refine ⟨h', ?_, ⟨hb', al, hal'⟩, hnf, hint⟩
  rw [← hhD]
  exact (Quotient.sound hs).symm
end Formalism.L2.Col
