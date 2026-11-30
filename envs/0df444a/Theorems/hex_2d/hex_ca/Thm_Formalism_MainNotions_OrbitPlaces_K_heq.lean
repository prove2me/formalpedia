-- Prove2me | Theorems.hex_2d.hex_ca.Thm_Formalism_MainNotions_OrbitPlaces_K_heq
-- name    : Formalism.MainNotions.OrbitPlaces.K_heq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:39:14.465087+00:00
-- url     : https://prove2.me/theorems/2dca3dcf-ab08-4e36-acc8-5506002b4ae4
-- title:
--   Orbit Places: K heq
-- statement:
--   The Orbit Places construction uses the K heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1587-L1590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1587-L1590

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

theorem Formalism.MainNotions.OrbitPlaces.K_heq {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C C' : ColumnChain R ι hc} (h : C = C') (i : ℕ)
    {φ : C.cls i → C.Y i → ℂ} {φ' : C'.cls i → C'.Y i → ℂ} (hφ : HEq φ φ') : HEq (C.K i φ) (C'.K i φ') := by sorry
