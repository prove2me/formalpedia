-- Prove2me | Theorems.hex_42.hex_3b.Thm_PositivityTheory_Xgf_isScalarTower_rat_of_ringHom
-- name    : PositivityTheory.Xgf.isScalarTower_rat_of_ringHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:20:02.055693+00:00
-- url     : https://prove2.me/theorems/423bebb5-34be-4f55-96aa-bf5146f50955
-- title:
--   Xgf: is Scalar Tower rat of ring Hom
-- statement:
--   The Xgf construction uses the is Scalar Tower rat of ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/NBasic.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/NBasic.lean#L8-L12

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_03.hex_be.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf

theorem PositivityTheory.Xgf.isScalarTower_rat_of_ringHom {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] (f : k →+* k') :
    letI : Algebra k k' := f.toAlgebra
    IsScalarTower ℚ k k' := by sorry
