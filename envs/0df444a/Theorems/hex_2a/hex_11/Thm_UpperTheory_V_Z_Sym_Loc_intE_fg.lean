-- Prove2me | Theorems.hex_2a.hex_11.Thm_UpperTheory_V_Z_Sym_Loc_intE_fg
-- name    : UpperTheory.V.Z.Sym.Loc.intE_fg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:21:06.317422+00:00
-- url     : https://prove2.me/theorems/2a11d39e-4ffe-5600-819b-ea7be99cc59c
-- title:
--   Loc: int E fg
-- statement:
--   The Loc construction uses the int E fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L209-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L209-L232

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
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Loc.intE_fg (h : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) :
    (Subalgebra.toSubmodule (integralClosure O (Etau K τ))).FG := by sorry
