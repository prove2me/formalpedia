-- Prove2me | Theorems.hex_3b.hex_dd.Thm_PositivityTheory_Rg_Rs_Re_infOfWeight_int
-- name    : PositivityTheory.Rg.Rs.Re.infOfWeight_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:46:32.70685+00:00
-- url     : https://prove2.me/theorems/3bdd2548-b019-5a10-9af8-8560e67e3f55
-- title:
--   Re: inf Of Weight int
-- statement:
--   The Re construction uses the inf Of Weight int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/DiscreteSpectrumUnitarity/ExhaustionRegularFiniteClause.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/DiscreteSpectrumUnitarity/ExhaustionRegularFiniteClause.lean#L48-L56

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_6e.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
import Definitions.hex_dc.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_CuspDiscrete
import Definitions.hex_c3.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_d2.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_ExhaustionRegularFiniteClause
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.Re
open GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem PositivityTheory.Rg.Rs.Re.infOfWeight_int {n : ℕ} (lam : Formalism.BasicNotions.DomWeight n) :
    ∀ x ∈ infOfWeight lam, ∀ y ∈ infOfWeight lam, ∃ k : ℤ, x - y = k := by sorry
