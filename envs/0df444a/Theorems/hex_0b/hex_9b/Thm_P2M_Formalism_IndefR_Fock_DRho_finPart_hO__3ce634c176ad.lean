-- Prove2me | Theorems.hex_0b.hex_9b.Thm_P2M_Formalism_IndefR_Fock_DRho_finPart_hO__3ce634c176ad
-- name    : P2M_Formalism_IndefR_Fock_DRho_finPart_hO__3ce634c176ad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:44.264071+00:00
-- url     : https://prove2.me/theorems/0b9b7555-7a08-5ef5-ae90-9a216fcf9c1d
-- title:
--   P2 M Formalism Indef R Fock DRho fin Part h O  3ce634c176ad: P2 M Formalism Indef R Fock DRho fin Part h O  3ce634c176ad
-- statement:
--   The P2 M Formalism Indef R Fock DRho fin Part h O  3ce634c176ad construction uses the P2 M Formalism Indef R Fock DRho fin Part h O  3ce634c176ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L499-L503
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L499-L503

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)

theorem P2M_Formalism_IndefR_Fock_DRho_finPart_hO__3ce634c176ad (a y : WO S T) (ha : ∀ i j, finPart D (a i j) = 0) : finPart D (hO S T a y) = 0 := by sorry

alias «Formalism».«IndefR».«Fock».«DRho».«finPart_hO'» := P2M_Formalism_IndefR_Fock_DRho_finPart_hO__3ce634c176ad
