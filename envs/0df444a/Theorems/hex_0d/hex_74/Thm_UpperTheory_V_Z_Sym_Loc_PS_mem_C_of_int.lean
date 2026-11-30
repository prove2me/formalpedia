-- Prove2me | Theorems.hex_0d.hex_74.Thm_UpperTheory_V_Z_Sym_Loc_PS_mem_C_of_int
-- name    : UpperTheory.V.Z.Sym.Loc.PS.mem_C_of_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:22:02.309528+00:00
-- url     : https://prove2.me/theorems/0d742158-f7a6-5ee8-9d5b-25fad943c31f
-- title:
--   PS: mem C of int
-- statement:
--   The PS construction uses the mem C of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/MemCOfInt.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/MemCOfInt.lean#L63-L68

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}

theorem UpperTheory.V.Z.Sym.Loc.PS.mem_C_of_int {z : (Etau K τ)ˣ} (h : IsIntegral O (z : Etau K τ))
    (h' : IsIntegral O ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ)) : z ∈ Cint O τ := by sorry
