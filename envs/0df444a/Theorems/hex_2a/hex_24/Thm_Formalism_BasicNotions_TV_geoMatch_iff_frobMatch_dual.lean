-- Prove2me | Theorems.hex_2a.hex_24.Thm_Formalism_BasicNotions_TV_geoMatch_iff_frobMatch_dual
-- name    : Formalism.BasicNotions.TV.geoMatch_iff_frobMatch_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:13:55.336163+00:00
-- url     : https://prove2.me/theorems/2a24fb02-c124-5236-8de4-1f2383a42429
-- title:
--   TV: geo Match iff frob Match dual
-- statement:
--   The TV construction uses the geo Match iff frob Match dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/InstLocalRingSymplecticCoefficients.lean#L1760-L1769
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/InstLocalRingSymplecticCoefficients.lean#L1760-L1769

import Definitions.hex_03.hex_bd.Def_Formalism_ConjugateSelfDual_StatementRest
import Mathlib
import Definitions.hex_01.hex_a2.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LiftInvariantsFinrankEq
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_4e.hex_49.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ScaleEps
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.BasicNotions
attribute [instance] VData.instHq VData.instMsA VData.instMsM
attribute [instance] VData.instTauA VData.instTauM VData.instScA VData.instScM VData.instMA VData.instMM
attribute [instance] VDataX.instRing VDataX.instDomain VDataX.instLocal VDataX.instAlg VDataX.instFin
  VDataX.instUnitaryDeformationRing VDataX.instS3alg VDataX.instS3gr
  VDataX.instSS4 VDataX.instSS4alg VDataX.instSS4gr VDataX.instAddCommGroupSelmer VDataX.instModuleSelmer VData.instDdRa VData.instDdRm
attribute [instance] VDataX.instS3hat VDataX.instS3hatL VDataX.instS3hatA VDataX.instCommRingSymplecticCoefficients VDataX.instDomainSymplecticCoefficients VDataX.instLocalRingSymplecticCoefficients
  VDataX.instAlgebraSymplecticCoefficients VDataX.instSS4hat VDataX.instSS4hatL VDataX.instSS4hatA
open Formalism.BasicNotions.TV
open Formalism.ConjugateSelfDual Filter Polynomial IsDedekindDomain

theorem Formalism.BasicNotions.TV.geoMatch_iff_frobMatch_dual {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {n l : ℕ} [Fact l.Prime] (ρ : G F Ω →* GL (Fin n) (Qbar l)) (ι : Qbar l →+* ℂ)
    (P : HeightOneSpectrum (𝓞 F) → ℂ[X]) : GeoMatch ρ ι P ↔ FrobMatch (dualGL ρ) ι P := by sorry
