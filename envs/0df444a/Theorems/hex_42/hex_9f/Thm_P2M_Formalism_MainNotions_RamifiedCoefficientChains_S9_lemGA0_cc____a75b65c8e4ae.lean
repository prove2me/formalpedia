-- Prove2me | Theorems.hex_42.hex_9f.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGA0_cc____a75b65c8e4ae
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGA0_cc____a75b65c8e4ae
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:41.244238+00:00
-- url     : https://prove2.me/theorems/429f4719-9919-5edb-802c-fc9e7aabcc90
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 lem GA0 cc    a75b65c8e4ae: P2 M Formalism Main Notions Ramified Coefficient Chains S9 lem GA0 cc    a75b65c8e4ae
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 lem GA0 cc    a75b65c8e4ae construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 lem GA0 cc    a75b65c8e4ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemGA0ConvVanish.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemGA0ConvVanish.lean#L42-L49

import Definitions.hex_83.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaGsOfLemGAB
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_93.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemGA0ConvVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGA0_cc____a75b65c8e4ae (W : LocWach PD LL O v n) (i : ZMod n) (h0 : PowerSeries.constantCoeff W.π₀₁ = 0) :
    PowerSeries.constantCoeff (W.lev i 1 W.π₀) = 0 := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«lemGA0_cc_π₀» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGA0_cc____a75b65c8e4ae
