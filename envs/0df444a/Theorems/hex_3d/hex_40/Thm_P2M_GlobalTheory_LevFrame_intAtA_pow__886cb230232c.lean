-- Prove2me | Theorems.hex_3d.hex_40.Thm_P2M_GlobalTheory_LevFrame_intAtA_pow__886cb230232c
-- name    : P2M_GlobalTheory_LevFrame_intAtA_pow__886cb230232c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:19:33.745253+00:00
-- url     : https://prove2.me/theorems/3d40af30-e8ee-5bb0-a329-14d43660ef22
-- title:
--   P2 M Global Theory Lev Frame int At A pow  886cb230232c: P2 M Global Theory Lev Frame int At A pow  886cb230232c
-- statement:
--   The P2 M Global Theory Lev Frame int At A pow  886cb230232c construction uses the P2 M Global Theory Lev Frame int At A pow  886cb230232c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeFramesRightTranslateDifferIntegralGL.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeFramesRightTranslateDifferIntegralGL.lean#L94-L98

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLPrincipalCongruenceOfColsCong
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop GlobalTheory.TopStep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevFrame
open Matrix GlobalTheory.CplPt
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LevFrame_intAtA_pow__886cb230232c {P : HeightOneSpectrum (𝓞 E)} {a : E ⊗[F] FiniteAdeleRing (𝓞 F) F} (h : IntAtA (F := F) P a) (m : ℕ) :
    IntAtA (F := F) P (a ^ m) := by sorry

alias «GlobalTheory».«LevFrame».«intAtA_pow'» := P2M_GlobalTheory_LevFrame_intAtA_pow__886cb230232c
