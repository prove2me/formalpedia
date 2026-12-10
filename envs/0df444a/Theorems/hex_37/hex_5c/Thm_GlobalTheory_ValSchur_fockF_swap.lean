-- Prove2me | Theorems.hex_37.hex_5c.Thm_GlobalTheory_ValSchur_fockF_swap
-- name    : GlobalTheory.ValSchur.fockF_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:24:27.248895+00:00
-- url     : https://prove2.me/theorems/375c9029-0479-5717-9681-606d7c9bfbff
-- title:
--   Val Schur: fock F swap
-- statement:
--   The Val Schur construction uses the fock F swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitOfUnitary.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitOfUnitary.lean#L16-L22

import Mathlib
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpace
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms Matrix MeasureTheory MvPolynomial
open Formalism.REAL (fockF)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ValSchur

theorem GlobalTheory.ValSchur.fockF_swap {σ : Type} (f g : MvPolynomial σ ℂ) : fockF f g = star (fockF g f) := by sorry
