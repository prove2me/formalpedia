-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.corollary_monotone_in_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:31:59.705168+00:00
-- url     : https://prove2.me/submissions/6c4e7efc-3893-4d67-9261-d810b2c4aff3

import Definitions.hex_e1.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalCorollaryOfDeRham
import Definitions.hex_ae.hex_d6.Def_Formalism_SharpRestriction_LevelLetterCocycles_Realised2Pf
import Definitions.hex_51.hex_9b.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_BkExtHolds
import Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec
import Definitions.hex_50.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfComplMax
import Definitions.hex_21.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeEveryTheory
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Definitions.hex_3e.hex_6a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfInputs
import Theorems.hex_75.hex_31.Thm_Formalism_MainNotions_N_Ln03_logb_nat_nonneg_sk
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing
namespace Formalism.MainNotions.N.Ln03
theorem _root_.solution (D : D7) (C C' : ℝ) (h : C ≤ C') (H : Conclusion2 D C) : Conclusion2 D C' := by
  intro l _ K LL n _ emb
  have H' := H l K LL n emb
  intro hL h11 T₁ T₂ F hG h1 h2 hF r b w S η j typ sz hr hj hn hJ hT hb hC
  obtain ⟨mm, k, e1, e2, e3⟩ := H' hL h11 T₁ T₂ F hG h1 h2 hF r b w S η j typ sz hr hj hn hJ hT
    (le_trans (by gcongr) hb) hC
  refine ⟨mm, k, e1, e2, le_trans e3 ?_⟩
  have hp : (11 : ℝ) ≤ ((D.loc l).PD K).p := by exact_mod_cast h11
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h ?_) ?_) ?_) ?_
  · positivity
  · positivity
  · have := logb_nat_nonneg_sk ((D.loc l).PD K).p (hCor b w S η sz) h11
    have h3 : (0 : ℝ) ≤ (((D.loc l).PD K).p : ℝ) - 1 := by linarith
    positivity
  · positivity
end Formalism.MainNotions.N.Ln03
