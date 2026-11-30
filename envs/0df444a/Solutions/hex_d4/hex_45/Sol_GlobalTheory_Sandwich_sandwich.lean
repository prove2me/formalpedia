-- Prove2me | solution 1 for GlobalTheory.Sandwich.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:04:32.869521+00:00
-- url     : https://prove2.me/submissions/ba3d0a71-1d8b-42bd-bc3b-3989692b0138

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_13.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityTensorAinfCoefficientsStatement
import Definitions.hex_d9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinf
import Theorems.hex_8e.hex_ca.Thm_GlobalTheory_Sandwich_frobenius_inclusion_X_eq_mul_Q
import Theorems.hex_00.hex_95.Thm_GlobalTheory_Sandwich_sandwich_of
import Theorems.hex_81.hex_94.Thm_P2M_GlobalTheory_Sandwich__RW_teichmuller_d76bad47cf81
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_T_frobenius_integrality_tensor_ainf_coefficients


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.Sandwich
namespace GlobalTheory.Sandwich
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (M0 h0 : ℕ) (N : Submodule (LetA S.O S.n) (S.W.DD T)), WClauses S E T M0 h0 N → (∀ y ∈ N, (S.inclR (E.io S.W.X)) ^ M0 • E.jD T y ∈ LinearMap.range (TWincl S.inclR T)) ∧ ∀ t : ↥T.L.T, (S.inclR (E.io S.W.X)) ^ h0 • ((1 : S.RW) ⊗ₜ[S.O] t) ∈ Submodule.span S.O {z : TW S.RW T | ∃ (a : S.RA), ∃ y ∈ N, z = S.inclR a • E.jD T y} := by
  intro D HW F l _ K s LL h S E T M0 h0 N hW
  have : Nontrivial S.O := inferInstanceAs (Nontrivial ↥(OL LL))
  refine sandwich_of S E (GlobalTheory.T.frobenius_integrality_tensor_ainf_coefficients l LL) (frobenius_inclusion_X_eq_mul_Q S E ?_) T M0 h0 N hW
  have hp : S.PD.p = l := (D.loc l).PD_p K
  rw [hp]
  exact φRW_teichmuller LL _
end GlobalTheory.Sandwich
