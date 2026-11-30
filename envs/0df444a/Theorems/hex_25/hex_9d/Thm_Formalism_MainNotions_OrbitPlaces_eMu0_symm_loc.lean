-- Prove2me | Theorems.hex_25.hex_9d.Thm_Formalism_MainNotions_OrbitPlaces_eMu0_symm_loc
-- name    : Formalism.MainNotions.OrbitPlaces.eMu0_symm_loc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:32:58.856143+00:00
-- url     : https://prove2.me/theorems/259d086c-e236-5c03-84c9-3cb8f0be1cc1
-- title:
--   Orbit Places: e Mu0 symm loc
-- statement:
--   The Orbit Places construction uses the e Mu0 symm loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1592-L1603
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1592-L1603

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {Dx : DivX D} {T : TwForms D}

theorem Formalism.MainNotions.OrbitPlaces.eMu0_symm_loc (T : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl) (j : ℕ) (hj : j ≤ D.R.m)
    (z : ((T.fm u D.what₂.mu0).lat j).V) (hz : z ∈ locW D.what₂.places w ((T.fm u D.what₂.mu0).lat j).L) :
    (T.eMu0 u j hj).symm z ∈ locW D.what₂.places w ((D.fm u).lat j).L := by sorry
