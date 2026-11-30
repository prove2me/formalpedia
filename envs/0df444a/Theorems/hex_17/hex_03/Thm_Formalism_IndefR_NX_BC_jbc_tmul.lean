-- Prove2me | Theorems.hex_17.hex_03.Thm_Formalism_IndefR_NX_BC_jbc_tmul
-- name    : Formalism.IndefR.NX.BC.jbc_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:39:54.38334+00:00
-- url     : https://prove2.me/theorems/17034df3-5b83-46c5-a472-7682c9a32649
-- title:
--   BC: jbc tmul
-- statement:
--   The BC construction uses the jbc tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/CoreBC.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/CoreBC.lean#L96-L98

import Definitions.hex_b4.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_GoodPartLeTypeSubspace
import Definitions.hex_ca.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_Objects
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX Formalism.IndefR.NX.BC
variable (Ks L0 L : Type) [Field L0] [Field Ks] [Field L] [Algebra Ks L0] [Algebra L0 L] [Algebra Ks L]
  [IsScalarTower Ks L0 L]
variable (WL : Type) [AddCommGroup WL] [Module L0 WL] [Module Ks WL] [IsScalarTower Ks L0 WL]
variable {W : (L0 →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {Ks L0 L WL}

theorem Formalism.IndefR.NX.BC.jbc_tmul (jj : ∀ τ : L0 →+* ℂ, WL →ₛₗ[τ] W τ) (σ : L →+* ℂ) (a : L) (x : WL) :
    jbc (Ks := Ks) jj σ (a ⊗ₜ[L0] x : L ⊗[L0] WL) = (σ a • jj (σ.comp (algebraMap L0 L)) x : W _) := by sorry
