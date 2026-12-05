-- Prove2me | Theorems.hex_2b.hex_38.Thm_GlobalTheory_RegSch_Inhab_cols_gram
-- name    : GlobalTheory.RegSch.Inhab.cols_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:13:50.976897+00:00
-- url     : https://prove2.me/theorems/2b38b220-8e50-50aa-8536-bc8760cab707
-- title:
--   Inhab: cols gram
-- statement:
--   The Inhab construction uses the cols gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L65-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L65-L95

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
open Matrix Formalism.UG
variable {A B : Type} [CommRing A] [CommRing B] (σ : A →+* A) {n m k : Type}
variable [Fintype n] [Fintype m] [Fintype k] [DecidableEq n] [DecidableEq m] [DecidableEq k]

theorem GlobalTheory.RegSch.Inhab.cols_gram (φ : A →+* B) {s : A} (h : σ s = s) (hs : φ (2 * (s * s)) = 1) {x y : Matrix n k A} {z : Matrix n m A}
    {G : Matrix n n A} (xx : cT σ x ⬝ (G ⬝ x) = 0) (xy : cT σ x ⬝ (G ⬝ y) = 1) (yx : cT σ y ⬝ (G ⬝ x) = 1)
    (yy : cT σ y ⬝ (G ⬝ y) = 0) (xz : cT σ x ⬝ (G ⬝ z) = 0) (yz : cT σ y ⬝ (G ⬝ z) = 0) (zx : cT σ z ⬝ (G ⬝ x) = 0)
    (zy : cT σ z ⬝ (G ⬝ y) = 0) {ε : m → Bool} (zz : (cT σ z ⬝ (G ⬝ z)).map φ = diagonal fun i => if ε i = true then 1 else -1)
    (e : n ≃ (k ⊕ m) ⊕ k) : ∃ ε' : n → Bool,
    (cT σ ((frameCols s x y z).submatrix id e) ⬝ G ⬝ (frameCols s x y z).submatrix id e).map φ =
      diagonal fun i => if ε' i = true then 1 else -1 := by sorry
