-- Prove2me | Theorems.hex_18.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_rel_iff_4d9dbfccafa3
-- name    : P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_rel_iff_4d9dbfccafa3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:19.328978+00:00
-- url     : https://prove2.me/theorems/18c001c7-e187-59dc-83a5-b02f0c39dbde
-- title:
--   P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer rel iff 4d9dbfccafa3: P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer rel iff 4d9dbfccafa3
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer rel iff 4d9dbfccafa3 construction uses the P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer rel iff 4d9dbfccafa3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L51-L65

import Mathlib
import Definitions.hex_0b.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StBoundedSectionTransfer
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_rel_iff_4d9dbfccafa3 {Ω Ω' : Type} [Field Ω] [Field Ω'] {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → Ω'}
    (hP : mCoordIdeal y' = mCoordIdeal y) {N D g h : MRing ι} {dN dD dg dh : K → ℕ}
    (hN : IsMultiHomog N dN) (hD : IsMultiHomog D dD) (hg : IsMultiHomog g dg) (hh : IsMultiHomog h dh)
    (hdeg : dg + dD = dN + dh) {s : Ω} {s' : Ω'} (hD0 : aeval y D ≠ 0) (hD0' : aeval y' D ≠ 0)
    (hs : aeval y N = s * aeval y D) (hs' : aeval y' N = s' * aeval y' D) :
    aeval y g = s * aeval y h ↔ aeval y' g = s' * aeval y' h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«BoundedSectionTransfer».«rel_iff» := P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_rel_iff_4d9dbfccafa3
