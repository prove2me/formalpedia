-- Prove2me | Theorems.hex_2d.hex_0c.Thm_P2M_Formalism_MainNotions_BridgeLemma__mass_eq_sum_inv_aut_card_1507f6a4b5e8
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mass_eq_sum_inv_aut_card_1507f6a4b5e8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:59:56.566753+00:00
-- url     : https://prove2.me/theorems/2d0c351f-5c36-5270-bf5d-5186f0b1d4a3
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mass eq sum inv aut card 1507f6a4b5e8: P2 M Formalism Main Notions Bridge Lemma  mass eq sum inv aut card 1507f6a4b5e8
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mass eq sum inv aut card 1507f6a4b5e8 construction uses the P2 M Formalism Main Notions Bridge Lemma  mass eq sum inv aut card 1507f6a4b5e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/HypothesesNumericalConsequences.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/HypothesesNumericalConsequences.lean#L19-L26

import Definitions.hex_6e.hex_7e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_IsPositiveDefiniteForm
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem P2M_Formalism_MainNotions_BridgeLemma__mass_eq_sum_inv_aut_card_1507f6a4b5e8 (h : V →ₗ⋆[K] V →ₗ[K] K) (L : Submodule (𝓞 K) V) (s : Finset (Submodule (𝓞 K) V))
    (hs : Formalism.ThetaLiftIndependence.IsClassReps h L s) :
    Formalism.HermitianLatticesTheory.mass h L = ∑ M ∈ s, ((Nat.card (Formalism.ThetaLiftIndependence.autL h M) : ℕ) : ℝ)⁻¹ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mass_eq_sum_inv_aut_card» := P2M_Formalism_MainNotions_BridgeLemma__mass_eq_sum_inv_aut_card_1507f6a4b5e8
