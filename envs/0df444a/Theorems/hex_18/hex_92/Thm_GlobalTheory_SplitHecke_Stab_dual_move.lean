-- Prove2me | Theorems.hex_18.hex_92.Thm_GlobalTheory_SplitHecke_Stab_dual_move
-- name    : GlobalTheory.SplitHecke.Stab.dual_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:48:48.271436+00:00
-- url     : https://prove2.me/theorems/1892eec9-3d92-58f0-93d1-c2efda5651bb
-- title:
--   Stab: dual move
-- statement:
--   The Stab construction uses the dual move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemHyperspecialIffGIntOfSuppAtSplit.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemHyperspecialIffGIntOfSuppAtSplit.lean#L36-L47

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_09.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemCompletedLatticeIffDualSplitPlaceStatement
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_AdelicLatMove_gram_mul_inv
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke GlobalTheory.SplitHecke.Stab
open GlobalTheory.AdelicLatMove (mt_mul mt_one gram_mul_inv)

theorem GlobalTheory.SplitHecke.Stab.dual_move {R K : Type} [CommRing R] [Field K] (c : R →+* R) (π : R →+* K) {n : ℕ}
    (G M N : Matrix (Fin n) (Fin n) R) (β : GL (Fin n) K) (h : G * N = (M.map c)ᵀ * G) (y : Fin n → R) :
    (fun i => π (c ((M *ᵥ y) i))) ᵥ* (G.map π * β.1) =
      ((fun i => π (c (y i))) ᵥ* (G.map π * β.1)) ᵥ* ((β⁻¹).1 * N.map π * β.1) := by sorry
