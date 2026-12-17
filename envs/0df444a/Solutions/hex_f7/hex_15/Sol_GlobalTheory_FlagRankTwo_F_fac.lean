-- Prove2me | solution 1 for GlobalTheory.FlagRankTwo.F_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:36.887846+00:00
-- url     : https://prove2.me/submissions/9f485001-043a-4d7a-92c2-ccb778e472ca

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BracketIndepOfCofactors
import Definitions.hex_16.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairChernExchangeIdentity
import Theorems.hex_ed.hex_95.Thm_GlobalTheory_FlagRankTwo_gs_mul
import Theorems.hex_87.hex_0d.Thm_GlobalTheory_FlagRankTwo_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.FlagRankTwo
namespace GlobalTheory.FlagRankTwo
theorem _root_.solution {S : Type*} [CommRing S] (k : ℕ) (y0 y1 y2 : S) : ∃ H : S,
    y0 ^ k + (y1 + y2) ^ k - y1 ^ k - (y0 + y2) ^ k = y2 * (y0 - y1) * H := by
  obtain ⟨H1, -, e1⟩ := key k (y1 + y2) (y0 + y2) y1
  obtain ⟨H2, e2, -⟩ := key k (y0 + y2) y0 y1
  refine ⟨-(H1 + H2), ?_⟩
  have f1 := gs_mul k (y1 + y2) y1
  have f0 := gs_mul k (y0 + y2) y0
  linear_combination -f1 + f0 + y2 * e1 + y2 * e2
end GlobalTheory.FlagRankTwo
