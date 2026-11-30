-- Prove2me | Theorems.hex_37.hex_1c.Thm_GlobalTheory_RationalUnitaryDomains_isDiscreteWithDomains_of_discrete
-- name    : GlobalTheory.RationalUnitaryDomains.isDiscreteWithDomains_of_discrete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:21:34.442828+00:00
-- url     : https://prove2.me/theorems/371cfdbc-1f82-5f20-97dd-9211fd4777ad
-- title:
--   Rational Unitary Domains: is Discrete With Domains of discrete
-- statement:
--   The Rational Unitary Domains construction uses the is Discrete With Domains of discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryRationalPointsCountableDiscreteFundDomain.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryRationalPointsCountableDiscreteFundDomain.lean#L9-L14

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure MeasureTheory
open GlobalTheory GlobalTheory.RationalUnitaryDomains

theorem GlobalTheory.RationalUnitaryDomains.isDiscreteWithDomains_of_discrete {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [hc : Countable Γ] [hd : DiscreteTopology Γ] : IsDiscreteWithDomains Γ := by sorry
