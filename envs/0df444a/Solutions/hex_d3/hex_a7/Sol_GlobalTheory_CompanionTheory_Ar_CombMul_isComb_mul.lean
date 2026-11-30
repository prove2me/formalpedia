-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CombMul.isComb_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:50.47934+00:00
-- url     : https://prove2.me/submissions/5f4144d4-5bc8-49df-a738-83ba40792153

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_85.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombMatrixMul
import Theorems.hex_fb.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_CombMul_isComb_pt_iff
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CombMul
namespace GlobalTheory.CompanionTheory.Ar.CombMul
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (F : Type) [Field F] (x : Sp F ⟶ S) (m n k : ℕ) (v : Fin n → (epsAt x ⟶ G)) (u : Fin m → (epsAt x ⟶ G)) (w : Fin k → (epsAt x ⟶ G)) (A : Matrix (Fin k) (Fin m) F) (C : Matrix (Fin m) (Fin n) F), (∀ i, IsTanAt G x (v i)) → (∀ i, IsComb (C i) v (u i)) → (∀ i, IsComb (A i) u (w i)) → ∀ i, IsComb ((A * C) i) v (w i) := by
  intro S G _ _ F _ x m n k v u w A C hv hu hw i
  obtain ⟨E, _, _, ⟨M⟩⟩ := lieModel_exists S G F x
  obtain ⟨e, rfl⟩ : ∃ e : Fin n → E, v = fun i => M.pt (e i) := by
    choose e he using fun i => M.onto (v i) (hv i)
    exact ⟨e, funext fun i => (he i).symm⟩
  obtain rfl : u = fun j => M.pt (∑ l, C j l • e l) :=
    funext fun j => (isComb_pt_iff M (C j) e (u j)).1 (hu j)
  have hwi := (isComb_pt_iff M (A i) _ (w i)).1 (hw i)
  rw [isComb_pt_iff, hwi]
  congr 1
  simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm
end GlobalTheory.CompanionTheory.Ar.CombMul
