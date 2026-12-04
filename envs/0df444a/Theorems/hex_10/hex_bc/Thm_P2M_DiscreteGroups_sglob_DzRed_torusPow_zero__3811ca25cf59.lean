-- Prove2me | Theorems.hex_10.hex_bc.Thm_P2M_DiscreteGroups_sglob_DzRed_torusPow_zero__3811ca25cf59
-- name    : P2M_DiscreteGroups_sglob_DzRed_torusPow_zero__3811ca25cf59
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:31:24.8275+00:00
-- url     : https://prove2.me/theorems/10bcdfe8-e7cf-5906-9c33-2c0580337a17
-- title:
--   P2 M Discrete Groups sglob Dz Red torus Pow zero  3811ca25cf59: P2 M Discrete Groups sglob Dz Red torus Pow zero  3811ca25cf59
-- statement:
--   The P2 M Discrete Groups sglob Dz Red torus Pow zero  3811ca25cf59 construction uses the P2 M Discrete Groups sglob Dz Red torus Pow zero  3811ca25cf59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedMat.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedMat.lean#L38-L41

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_15.hex_a3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedSupp
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem P2M_DiscreteGroups_sglob_DzRed_torusPow_zero__3811ca25cf59 {n : ℕ} : Iwasawa.torusPow K n 0 = 1 := by sorry

alias «DiscreteGroups».«sglob».«DzRed».«torusPow_zero'» := P2M_DiscreteGroups_sglob_DzRed_torusPow_zero__3811ca25cf59
