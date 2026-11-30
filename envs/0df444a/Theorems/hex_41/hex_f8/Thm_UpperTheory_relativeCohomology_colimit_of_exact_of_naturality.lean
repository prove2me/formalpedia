-- Prove2me | Theorems.hex_41.hex_f8.Thm_UpperTheory_relativeCohomology_colimit_of_exact_of_naturality
-- name    : UpperTheory.relativeCohomology_colimit_of_exact_of_naturality
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:06:16.194195+00:00
-- url     : https://prove2.me/theorems/41f83318-bb67-4293-a474-6d8407fc53fd
-- title:
--   Upper Theory: relative Cohomology colimit of exact of naturality
-- statement:
--   The Upper Theory construction uses the relative Cohomology colimit of exact of naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RelativeCohomologyColimitOfExactOfNaturality.lean#L248-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RelativeCohomologyColimitOfExactOfNaturality.lean#L248-L261

import Mathlib
import Definitions.hex_c3.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_BridgeYfiPf
import Definitions.hex_78.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfCone
import Definitions.hex_71.hex_47.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCohomologyColimitOfExactOfNaturality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory.Cb.RelativeCohomologyColimit LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
  LateralTheory.E.SecondDegreeKilling.Nbhd LateralTheory.E.NeighbourhoodKilling LateralTheory.E.SecondDegreeKilling LateralTheory.E.Bridge_yfiPf
attribute [local instance] LateralTheory.E.Bridge_yfiPf.Sys.cat LateralTheory.E.Bridge_yfiPf.Sys.filt LateralTheory.E.Bridge_yfiPf.Sys.ring

theorem UpperTheory.relativeCohomology_colimit_of_exact_of_naturality :
    LateralTheory.E.NeighbourhoodKilling.ObsExact → LateralTheory.E.NeighbourhoodKilling.ObsNat → LateralTheory.E.Bridge_yfiPf.Pack := by sorry
