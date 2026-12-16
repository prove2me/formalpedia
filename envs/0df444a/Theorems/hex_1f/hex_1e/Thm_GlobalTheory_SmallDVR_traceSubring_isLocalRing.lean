-- Prove2me | Theorems.hex_1f.hex_1e.Thm_GlobalTheory_SmallDVR_traceSubring_isLocalRing
-- name    : GlobalTheory.SmallDVR.traceSubring_isLocalRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:57:21.072175+00:00
-- url     : https://prove2.me/theorems/1f1ed301-3d39-5221-93eb-6d8ca790ac12
-- title:
--   Small DVR: trace Subring is Local Ring
-- statement:
--   The Small DVR construction uses the trace Subring is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountableCompleteDvrExtension.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountableCompleteDvrExtension.lean#L38-L42

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_5b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCompleteDvrExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SmallDVR
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem GlobalTheory.SmallDVR.traceSubring_isLocalRing (K₀ : Subfield (FractionRing V)) : IsLocalRing (traceSubring K₀) := by sorry
