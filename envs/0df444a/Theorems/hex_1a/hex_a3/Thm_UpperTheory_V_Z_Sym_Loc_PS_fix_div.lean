-- Prove2me | Theorems.hex_1a.hex_a3.Thm_UpperTheory_V_Z_Sym_Loc_PS_fix_div
-- name    : UpperTheory.V.Z.Sym.Loc.PS.fix_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:22:03.314136+00:00
-- url     : https://prove2.me/theorems/1aa3df05-e0ee-5c13-b5e9-69e3f9f17225
-- title:
--   PS: fix div
-- statement:
--   The PS construction uses the fix div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/MemCOfInt.lean#L360-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/MemCOfInt.lean#L360-L393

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
variable [IsDomain O] [IsDiscreteValuationRing O]

theorem UpperTheory.V.Z.Sym.Loc.PS.fix_div {Δ : K} (L : IsLoc O Δ) {S : Set (Etau K τ)} {t t' : K} {y : (Etau K τ)ˣ} (hy : Gen O τ S y)
    (h : IsFixP O τ t S) (h' : IsFixP O τ t' S) (ht : t ≠ 0) : ∃ r : O, t' = algebraMap O K r * t := by sorry
