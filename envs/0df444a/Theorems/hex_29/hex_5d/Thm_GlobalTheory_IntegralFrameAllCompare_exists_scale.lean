-- Prove2me | Theorems.hex_29.hex_5d.Thm_GlobalTheory_IntegralFrameAllCompare_exists_scale
-- name    : GlobalTheory.IntegralFrameAllCompare.exists_scale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:06:23.829935+00:00
-- url     : https://prove2.me/theorems/295ddb66-cb6c-4984-9852-c25794f4cd5b
-- title:
--   Integral Frame All Compare: exists scale
-- statement:
--   The Integral Frame All Compare construction uses the exists scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/VVNonnegIffLeOne.lean#L56-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/VVNonnegIffLeOne.lean#L56-L76

import Mathlib
import Definitions.hex_2d.hex_28.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllFree
import Definitions.hex_c6.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_IntegralFrameAcquisition
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_68.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_VVNonnegIffLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.IntegralFrameAllCompare
open NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.IntegralFrameAcquisition
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K]
variable {W L : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field L] [Algebra W L]
  [IsFractionRing W L]

theorem GlobalTheory.IntegralFrameAllCompare.exists_scale (i : K →+* L) (hi : ∀ a : V, i (algebraMap V K a) ∈ Set.range (algebraMap W L)) :
    ∃ r : ℕ, ∀ x : K, vV W (i x) = (r : ℤ) * vV V x := by sorry
