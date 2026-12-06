-- Prove2me | Theorems.hex_48.hex_45.Thm_GlobalTheory_T_downwardLevelMove_reaches_kernelLattice
-- name    : GlobalTheory.T.downwardLevelMove_reaches_kernelLattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:24:30.920575+00:00
-- url     : https://prove2.me/theorems/4845b278-5c1e-5987-9ecc-be7a8bddf118
-- title:
--   T: downward Level Move reaches kernel Lattice
-- statement:
--   The T construction uses the downward Level Move reaches kernel Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DownwardLevelMoveReachesKernelLatticeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DownwardLevelMoveReachesKernelLatticeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownwardLevelMoveReachesKernelLattice
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_18.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownwardLevelMoveReachesKernelLatticeStatement
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.downwardLevelMove_reaches_kernelLattice : ∀ (D : D7) (u : D.what₂.Word) (A : AtTTied u) (i : ℕ) (hi : i ≤ D.R.m) (P : LvTied u A i hi) (K : ClsTied u i hi) (v : (D.mem u).A.vT) (c c' : (D.mem u).C.cls i) (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c)) (γ : GL (Fin (D.R.N i)) D.host.E), loc (A.res v) (mulLat γ.1 (Ld D u i hi c')) = loc (A.res v) (clsCrd D u i hi c) → (∀ (x : ↥(Ld D u i hi c')) (hx : γ.1 *ᵥ x.1 ∈ Lk A i hi v c), (D.fm u).fv i v c' (P.pr v c' x) = g (P.prk v c ⟨_, hx⟩)) → ((pc P v c').act (glE γ)).L = loc (A.res v) (Lk A i hi v c) ∧ ∀ x ∈ loc (A.res v) (Lk A i hi v c), ((pc P v c').act (glE γ)).f x = g (locExt (A.res v) (Lk A i hi v c) (P.prk v c) x) := by sorry
