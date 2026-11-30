-- Prove2me | Theorems.hex_46.hex_0a.Thm_SYK_CLT_hermiteMulti_single_two
-- name    : SYK.CLT.hermiteMulti_single_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:02.462181+00:00
-- url     : https://prove2.me/theorems/460a8b4e-7894-5119-9e00-f6673588b94b
-- title:
--   CLT: hermite Multi single two
-- statement:
--   The diagonal degree-two Hermite product is `g_I² - 1`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaos.lean#L55-L64
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaos.lean#L55-L64

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.hermiteMulti_single_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ι) (g : ι → ℝ) :
    hermiteMulti (Pi.single I 2) g = g I ^ 2 - 1 := by sorry
