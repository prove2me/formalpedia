-- Prove2me | Theorems.hex_2a.hex_e4.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_star_quad
-- name    : UpperTheory.V.Z.Sym.Loc.isIntegral_star_quad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:21:04.205286+00:00
-- url     : https://prove2.me/theorems/2ae437fd-df2a-5769-8a8b-fea94233d557
-- title:
--   Loc: is Integral star quad
-- statement:
--   The Loc construction uses the is Integral star quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L196-L203

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc

theorem UpperTheory.V.Z.Sym.Loc.isIntegral_star_quad {O K : Type} [CommRing O] [CommRing K] [Algebra O K] {a b : K}
    {x : QuadraticAlgebra K a b} (hx : IsIntegral O x) : IsIntegral O (star x) := by sorry
