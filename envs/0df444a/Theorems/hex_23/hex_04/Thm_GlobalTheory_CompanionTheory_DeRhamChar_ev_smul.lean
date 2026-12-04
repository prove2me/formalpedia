-- Prove2me | Theorems.hex_23.hex_04.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_smul
-- name    : GlobalTheory.CompanionTheory.DeRhamChar.ev_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:11:54.09336+00:00
-- url     : https://prove2.me/theorems/2304df48-f9f3-50b0-b5f6-e8d0a24e8498
-- title:
--   De Rham Char: ev smul
-- statement:
--   The De Rham Char construction uses the ev smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitDetEmbMat.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitDetEmbMat.lean#L29-L34

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DeRhamChar
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cmp.JumpDict GlobalTheory.Cmp.SmallJumps
open scoped Classical
variable {Qp Om LL BdR : Type} [Field Qp] [Field Om] [Field LL] [CommRing BdR]
  [Algebra Qp Om] [Algebra Qp LL] [Algebra Qp BdR] [Algebra Om BdR] [IsScalarTower Qp Om BdR]

theorem GlobalTheory.CompanionTheory.DeRhamChar.ev_smul (σ : LL →ₐ[Qp] Om) (c : LL) (z : (Fin 1 → LL) ⊗[Qp] BdR) :
    ev σ (c • z) = algebraMap Om BdR (σ c) * ev σ z := by sorry
