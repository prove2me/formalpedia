-- Prove2me | Theorems.hex_2a.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_card_add_one_le_ringKrullDim_505a5bd24bfd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_card_add_one_le_ringKrullDim_505a5bd24bfd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:15:29.870723+00:00
-- url     : https://prove2.me/theorems/2a606d72-5ebb-557c-a35c-133b7a4f46df
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg card add one le ring Krull Dim 505a5bd24bfd: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg car
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg card add one le ring Krull Dim 505a5bd24bfd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg card add one le ring Krull Dim 505a5bd24bfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L174-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L174-L186

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_card_add_one_le_ringKrullDim_505a5bd24bfd {V : Ideal (MRing ι)} (hV : IsMultiProjPrime V)
    (hh : IsHorizontal V) :
    ((Fintype.card K + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MRing ι ⧸ V) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenHeightsNonneg».«card_add_one_le_ringKrullDim» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_card_add_one_le_ringKrullDim_505a5bd24bfd
