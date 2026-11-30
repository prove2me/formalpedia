-- Prove2me | Theorems.hex_20.hex_c1.Thm_UpperTheory_V_Z_Sym_Glob_int_conj
-- name    : UpperTheory.V.Z.Sym.Glob.int_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:22:46.177318+00:00
-- url     : https://prove2.me/theorems/20c1d952-81bb-53e3-b617-5d62a1e9ca5c
-- title:
--   Glob: int conj
-- statement:
--   The Glob construction uses the int conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSStab.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSStab.lean#L89-L100

import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}

theorem UpperTheory.V.Z.Sym.Glob.int_conj (y k : DA Δ) (hk : ∀ v, k.1 v ∈ KD (cv v Δ) (Ov v)) {n n' : ℕ}
    (h : ∀ v i j, IsIntegral (Ov v) ((n : Lsq (Kv v) (cv v Δ)) * mt (y.1 v) i j))
    (h' : ∀ v i j, IsIntegral (Ov v) ((n' : Lsq (Kv v) (cv v Δ)) * mt (y⁻¹.1 v) i j)) (v : Pl F) (i j : Fin 2) :
    IsIntegral (Ov v) (((n * n' : ℕ) : Lsq (Kv v) (cv v Δ)) * mt ((y * k * y⁻¹).1 v) i j) := by sorry
