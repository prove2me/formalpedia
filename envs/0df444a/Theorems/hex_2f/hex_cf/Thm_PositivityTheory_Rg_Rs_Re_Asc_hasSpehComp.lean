-- Prove2me | Theorems.hex_2f.hex_cf.Thm_PositivityTheory_Rg_Rs_Re_Asc_hasSpehComp
-- name    : PositivityTheory.Rg.Rs.Re.Asc.hasSpehComp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:21:34.775003+00:00
-- url     : https://prove2.me/theorems/2fcff340-6987-54ed-ab5c-9e30477bbb42
-- title:
--   Asc: has Speh Comp
-- statement:
--   The Asc construction uses the has Speh Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/DiscreteSpectrumUnitarity/UsedAsc.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/DiscreteSpectrumUnitarity/UsedAsc.lean#L31-L47

import Definitions.hex_d2.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_ExhaustionRegularFiniteClause
import Definitions.hex_a4.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_Clause3Asc
import Definitions.hex_1b.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PInfAsc
import Definitions.hex_28.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ContinuousAT
import Mathlib
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_ea.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_UsedAsc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.Re PositivityTheory.Rg.Rs.Re.Asc

theorem PositivityTheory.Rg.Rs.Re.Asc.hasSpehComp (h3 : Clause3Asc) (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL)
    {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N a d : ℕ} (hN : 1 ≤ N)
    {V : Submodule ℂ (Sm E N)} (hV : IsDiscrete V) {π : CuspSub E a} (hn : IsNormalised π) (e : AscEmb V π d) :
    HasSpehComp V π d := by sorry
