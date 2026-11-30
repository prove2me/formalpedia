-- Prove2me | Theorems.hex_3f.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_grLat_shear
-- name    : GlobalTheory.CompanionTheory.Ar.HT.LatTest.grLat_shear
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:52:48.575297+00:00
-- url     : https://prove2.me/theorems/3fccaf83-cb32-4230-a3a1-aa7dc1cf4868
-- title:
--   Lat Test: gr Lat shear
-- statement:
--   The Lat Test construction uses the gr Lat shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L272-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L272-L286

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]

theorem GlobalTheory.CompanionTheory.Ar.HT.LatTest.grLat_shear (b : Basis (Fin 2) C V) (a : C) :
    grLat (Submodule.span O {b 0, a • b 0 + b 1}) b 0 = Submodule.span O {(1 : C)} := by sorry
