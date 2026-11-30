-- Prove2me | Theorems.hex_29.hex_64.Thm_GlobalTheory_SplitScalar_psi_skew_ne
-- name    : GlobalTheory.SplitScalar.psi_skew_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:55:43.867547+00:00
-- url     : https://prove2.me/theorems/29640c5f-7d2a-506e-bc16-3900bc8084f0
-- title:
--   Split Scalar: psi skew ne
-- statement:
--   The Split Scalar construction uses the psi skew ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NotMemSpanOfCommute.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NotMemSpanOfCommute.lean#L83-L88

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.SplitScalar.psi_skew_ne {x y : WO S T} (h : ψ (symplO S T x y) ≠ 1) : ψ (symplO S T y x) ≠ 1 := by sorry
