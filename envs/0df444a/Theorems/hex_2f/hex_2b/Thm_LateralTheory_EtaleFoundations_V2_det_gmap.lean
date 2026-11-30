-- Prove2me | Theorems.hex_2f.hex_2b.Thm_LateralTheory_EtaleFoundations_V2_det_gmap
-- name    : LateralTheory.EtaleFoundations.V2.det_gmap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:49.655477+00:00
-- url     : https://prove2.me/theorems/2f2b1a04-85b3-503c-9d69-aea1f14ffff3
-- title:
--   V2: det gmap
-- statement:
--   The V2 construction uses the det gmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsNaturalEtaleKummerDegreeTwoValueOfRootsKum.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsNaturalEtaleKummerDegreeTwoValueOfRootsKum.lean#L50-L53

import Definitions.hex_2a.hex_fd.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleKummerChernClassCochainOfDegreeValues
import Definitions.hex_df.hex_bf.Def_Development_EtaleCohomology_TateTwists_ExistsNaturalEtaleKummerDegreeTwoValueOfRootsKum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.V2

theorem LateralTheory.EtaleFoundations.V2.det_gmap {V U : Scheme.{0}} (g : V ⟶ U) (m : GL (Fin 1) Γ(U, ⊤)) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map g.appTop.hom m) = Units.map g.appTop.hom.toMonoidHom (Matrix.GeneralLinearGroup.det m) := by sorry
