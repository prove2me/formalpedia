-- Prove2me | Theorems.hex_04.hex_e8.Thm_GlobalTheory_ConjSeq_RankConj_bcSubEquiv_apply
-- name    : GlobalTheory.ConjSeq.RankConj.bcSubEquiv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T22:29:19.241491+00:00
-- url     : https://prove2.me/theorems/04e85480-df67-55c5-aae0-ff73947fc908
-- title:
--   Rank Conj: bc Sub Equiv apply
-- statement:
--   The Rank Conj construction uses the bc Sub Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateFiltrationHodgeSubSecond.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateFiltrationHodgeSubSecond.lean#L71-L72

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_88.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateFiltrationHodgeSubSecond
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConjSeq GlobalTheory.ConjSeq.RankConj
open GlobalTheory.Published.AbelianDeRham (bcMor)
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {M M' : Type*} [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R' M'] (f : M →ₛₗ[algebraMap R R'] M') (P : Submodule R M)
variable {f P}
variable (f P)
variable {f P}

theorem GlobalTheory.ConjSeq.RankConj.bcSubEquiv_apply (hf : Function.Bijective (liftSemi f)) {N : Submodule R M} (h : IsCompl P N)
    (z : R' ⊗[R] P) : (bcSubEquiv hf h z : M') = bcSub f P z := by sorry
