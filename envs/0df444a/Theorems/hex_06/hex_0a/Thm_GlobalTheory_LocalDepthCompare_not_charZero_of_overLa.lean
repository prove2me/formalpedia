-- Prove2me | Theorems.hex_06.hex_0a.Thm_GlobalTheory_LocalDepthCompare_not_charZero_of_overLa
-- name    : GlobalTheory.LocalDepthCompare.not_charZero_of_overLa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:30:59.411106+00:00
-- url     : https://prove2.me/theorems/060a2e99-f3df-4986-aba5-7496b000fbe0
-- title:
--   Local Depth Compare: not char Zero of over La
-- statement:
--   The Local Depth Compare construction uses the not char Zero of over La property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsOverLaOfNotCharZero.lean#L48-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsOverLaOfNotCharZero.lean#L48-L69

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_98.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOverLaOfNotCharZero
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
open NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS)
open Formalism.L2.Pj
open GlobalTheory GlobalTheory.LocalDepthCompare
variable {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K'] [Algebra V K']
  [IsFractionRing V K']
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LocalDepthCompare.not_charZero_of_overLa {la : HeightOneSpectrum (𝓞 K)} {io : K →+* K'} {e : ℕ}
    (ho : OverLa la V io e) : ¬ CharZero (ResidueField V) := by sorry
