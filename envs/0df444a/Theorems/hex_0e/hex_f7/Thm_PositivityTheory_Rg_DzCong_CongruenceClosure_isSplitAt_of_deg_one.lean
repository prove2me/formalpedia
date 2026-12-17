-- Prove2me | Theorems.hex_0e.hex_f7.Thm_PositivityTheory_Rg_DzCong_CongruenceClosure_isSplitAt_of_deg_one
-- name    : PositivityTheory.Rg.DzCong.CongruenceClosure.isSplitAt_of_deg_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:09:03.514701+00:00
-- url     : https://prove2.me/theorems/0ef7071c-9e39-5586-888a-26d57b5950af
-- title:
--   Congruence Closure: is Split At of deg one
-- statement:
--   The Congruence Closure construction uses the is Split At of deg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/TameCongruences/LocallyConstantOneCochain.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/TameCongruences/LocallyConstantOneCochain.lean#L14-L38

import Mathlib
import Definitions.hex_0f.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_TameCongruences_SupercuspidalNoUnipotentFixed
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_0f.hex_85.Def_Formalism_PadicSubsetSums_StableGradedCounts_DegreeOneSplit
import Definitions.hex_e9.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_TameCongruences_LocallyConstantOneCochain
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCong PositivityTheory.Rg.DzCong.CongruenceClosure

theorem PositivityTheory.Rg.DzCong.CongruenceClosure.isSplitAt_of_deg_one {E : Type} [Field E] [NumberField E] [IsCMField E] (v : HeightOneSpectrum (𝓞 E))
    (hf : v.asIdeal.inertiaDeg ℤ = 1) (he : v.asIdeal.ramificationIdx ℤ = 1) : IsSplitAt v := by sorry
