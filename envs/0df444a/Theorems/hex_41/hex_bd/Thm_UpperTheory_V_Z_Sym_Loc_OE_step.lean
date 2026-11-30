-- Prove2me | Theorems.hex_41.hex_bd.Thm_UpperTheory_V_Z_Sym_Loc_OE_step
-- name    : UpperTheory.V.Z.Sym.Loc.OE.step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:28:07.659787+00:00
-- url     : https://prove2.me/theorems/41bdf8c2-f348-58bb-a5d6-57701cbf94c8
-- title:
--   OE: step
-- statement:
--   The OE construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/BilinearSmul/BSmulRight.lean#L167-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/BilinearSmul/BSmulRight.lean#L167-L355

import Definitions.hex_d2.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NormEx
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_39.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_BilinearSmul_BSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.OE
open IsLocalRing QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}

theorem UpperTheory.V.Z.Sym.Loc.OE.step (L : IsLoc O Δ) (M : Submodule O (Fin 3 → Lsq K Δ)) (hfg : M.FG) (hd : ∀ y, y ∈ M ↔ ∀ x ∈ M, IsInt O (B x y))
    {a b : Fin 3 → Lsq K Δ} (ha : a ∈ M) (hb : b ∈ M) (ha' : a = 0 ∨ B a a = 1) (hb' : b = 0 ∨ B b b = 1) (hab : B a b = 0) :
    ∃ e ∈ M, B e e = 1 ∧ B e a = 0 ∧ B e b = 0 := by sorry
