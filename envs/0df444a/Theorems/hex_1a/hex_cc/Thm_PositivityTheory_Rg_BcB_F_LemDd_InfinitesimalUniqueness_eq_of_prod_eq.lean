-- Prove2me | Theorems.hex_1a.hex_cc.Thm_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalUniqueness_eq_of_prod_eq
-- name    : PositivityTheory.Rg.BcB.F.LemDd.InfinitesimalUniqueness.eq_of_prod_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:04:01.333483+00:00
-- url     : https://prove2.me/theorems/1accdb67-40bf-578e-bc08-0c32bb1b1dcf
-- title:
--   Infinitesimal Uniqueness: eq of prod eq
-- statement:
--   The Infinitesimal Uniqueness construction uses the eq of prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/PolynomialPairSpaces/InfUniq.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/PolynomialPairSpaces/InfUniq.lean#L26-L35

import Definitions.hex_ea.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InfParts
import Definitions.hex_22.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PolynomialPairSpaces_InfUniq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemDd PositivityTheory.Rg.BcB.F.LemDd.InfinitesimalUniqueness

theorem PositivityTheory.Rg.BcB.F.LemDd.InfinitesimalUniqueness.eq_of_prod_eq (m m' : Multiset ℂ) (h : ∀ u : ℂ, (m.map fun x => u + x).prod = (m'.map fun x => u + x).prod) :
    m = m' := by sorry
