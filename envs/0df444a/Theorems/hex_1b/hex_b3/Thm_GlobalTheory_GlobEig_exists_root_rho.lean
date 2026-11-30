-- Prove2me | Theorems.hex_1b.hex_b3.Thm_GlobalTheory_GlobEig_exists_root_rho
-- name    : GlobalTheory.GlobEig.exists_root_rho
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:48.08121+00:00
-- url     : https://prove2.me/theorems/1bb3f5df-494a-5c9a-8ce7-a594171044a9
-- title:
--   Glob Eig: exists root rho
-- statement:
--   The Glob Eig construction uses the exists root rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L135-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L135-L152

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.GlobEig
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.GlobEig.exists_root_rho (G : HTGroup p) (τ : G.F →+* PadicAlgCl p) (hτ : LiesOver G.Kq G.u τ)
    (x : G.C) (μ : PadicAlgCl p) (hμ : ((minpoly G.F x).map τ).IsRoot μ) :
    ∃ (i : Fin G.m) (ν : PadicAlgCl p), ‖ν‖ = ‖μ‖ ∧
      ((G.rho i x).charpoly.map (algebraMap (G.Fw i) (PadicAlgCl p))).IsRoot ν := by sorry
