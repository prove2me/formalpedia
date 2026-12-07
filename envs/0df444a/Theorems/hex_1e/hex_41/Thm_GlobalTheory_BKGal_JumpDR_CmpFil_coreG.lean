-- Prove2me | Theorems.hex_1e.hex_41.Thm_GlobalTheory_BKGal_JumpDR_CmpFil_coreG
-- name    : GlobalTheory.BKGal.JumpDR.CmpFil.coreG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:00.880812+00:00
-- url     : https://prove2.me/theorems/1e41e96d-a9ad-5004-8174-a04b798d2ad5
-- title:
--   Cmp Fil: core G
-- statement:
--   The Cmp Fil construction uses the core G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCompletionFiltrationIffDeRhamFiltration.lean#L64-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCompletionFiltrationIffDeRhamFiltration.lean#L64-L192

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealPowerMembershipDivisible
import Definitions.hex_5c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinMulBijectiveShiftsFiltrationVStatement
import Definitions.hex_f6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEisensteinPowMulPhiMatrixInvAhatStatement
import Definitions.hex_0c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HsumMulEisensteinCompletionPowIntegralStatement
import Definitions.hex_0d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRImageBcrisEqAinfHatCoordinates
import Definitions.hex_a7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBasisImagesBasisBdRplusStatement
import Definitions.hex_64.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletionFiltrationIffDeRhamFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.CmpFil
set_option maxHeartbeats 1000000

theorem GlobalTheory.BKGal.JumpDR.CmpFil.coreG {l : ℕ} [Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
    [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
    [NormedAlgebra ℚ_[l] K] [CompleteSpace K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : PhiMod O K l e a ι) {W : Type} [AddCommGroup W] (A : OD l O →+ (W →+ W)) (Fil : ℤ → W → Prop)
    (amul : ∀ x y v, A (x * y) v = A x (A y v)) (aone : ∀ v, A 1 v = v)
    (hbij : Function.Bijective (A (ϖ.iD t K (fun _ => Ehat O K l e))))
    (hS : ∀ (y : W) (j : ℤ), Fil j y ↔ Fil (j + 1) (A (ϖ.iD t K (fun _ => Ehat O K l e)) y))
    (gB : ι → W) (β : ℕ) (y : ZMod a → ι → ι → Ahat O K l e)
    (hy : ∀ τ j i, algebraMap (Ahat O K l e) (AhatE O K l e) (y τ j i) = algebraMap (Ahat O K l e) (AhatE O K l e) (Ehat O K l e) ^ β * hat O l e (P.mxInv τ j i))
    (f : ι → W) (hf1 : ∀ i, A ((ϖ.iD t K (fun _ => Ehat O K l e)) ^ β) (f i) = ∑ j, A (ϖ.iD t K (fun τ => y τ j i)) (gB j))
    (hspan : ∀ v, Fil 0 v ↔ ∃ d : ι → OD l O, v = ∑ i, A (d i) (f i))
    (hind : ∀ d : ι → OD l O, ∑ i, A (d i) (f i) = 0 → ∀ i, d i = 0)
    {n : ℕ} (s : Fin n → ZMod a → Ahat O K l e) (m : Fin n → P.MMl) (g : Fin n → W)
    (hC : ∀ (s' : Fin n → ZMod a → Ahat O K l e) (c : ZMod a → ι → Ahat O K l e), (∀ τ j, algebraMap (Ahat O K l e) (AhatE O K l e) (c τ j) = ∑ i, hat O l e (P.mxInv τ j i) * GlobalTheory.BKGal.JumpDR.hsum P s' (fun k => (m k).1) τ i) → ∑ k, A (ϖ.iD t K (s' k)) (g k) = ∑ j, A (ϖ.iD t K (fun τ => c τ j)) (gB j))
    (hE1 : ∃ (N : ℕ) (x : ZMod a → ι → Ahat O K l e), ∀ τ i, algebraMap (Ahat O K l e) (AhatE O K l e) (x τ i) = algebraMap (Ahat O K l e) (AhatE O K l e) (Ehat O K l e) ^ N * GlobalTheory.BKGal.JumpDR.hsum P s (fun k => (m k).1) τ i)
    (j : ℤ) :
    GlobalTheory.BKGal.JumpDR.InEhat O K l e j (GlobalTheory.BKGal.JumpDR.hsum P s (fun k => (m k).1)) ↔ Fil j (∑ k, A (ϖ.iD t K (s k)) (g k)) := by sorry
