-- Prove2me | Theorems.hex_43.hex_34.Thm_GlobalTheory_FinTrace_isAffineOpen_preimage
-- name    : GlobalTheory.FinTrace.isAffineOpen_preimage
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:28:59.052382+00:00
-- url     : https://prove2.me/theorems/4334e177-129b-5f06-9316-f11d093efacb
-- title:
--   Fin Trace: is Affine Open preimage
-- statement:
--   The Fin Trace construction uses the is Affine Open preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L111-L112

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB
open GlobalTheory.FlatNorm (FreeOpen)
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
omit [Flat f] [LocallyOfFinitePresentation f]

theorem GlobalTheory.FinTrace.isAffineOpen_preimage {V : Y.Opens} (hV : IsAffineOpen V) : IsAffineOpen (f ⁻¹ᵁ V) := by sorry
