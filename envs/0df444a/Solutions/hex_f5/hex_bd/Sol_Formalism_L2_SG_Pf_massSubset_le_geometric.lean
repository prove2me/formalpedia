-- Prove2me | solution 1 for Formalism.L2.SG.Pf.massSubset_le_geometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:51:21.863654+00:00
-- url     : https://prove2.me/submissions/18804cb4-98fa-490f-b42e-435ce94da410

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_de.hex_50.Thm_Formalism_L2_SG_Pf_massE_eq
import Theorems.hex_a8.hex_65.Thm_Formalism_L2_SG_Pf_massS_le_finsum
import Theorems.hex_7c.hex_ce.Thm_Formalism_HermitianLatticeCounting_Final_S4_geomPowers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hOK : M.OK) {k : ℕ} (hk : 2 ≤ k) {R : Reps P} (hBB : StepBB P) (hC2 : MassBoundIndexSets k R)
    (hH : 1 ≤ P.Hp) (d : Datum P) (hs : Summable (fun t : R.RT d => mu P t.1)) (S : Term V M r → Prop) (N : ℕ)
    (h : ∀ t ∈ R.RT d, S t → Icard H t ≤ qF F ^ N) :
    massS R d S ≤ 2 * A0 P * ((qF F : ℝ) ^ N) ^ (k - 1) := by
  have hq2 := two_le_residue_card hOK
  have hA0 : 0 ≤ A0 P := by unfold A0; exact pow_nonneg (by linarith) _
  calc massS R d S ≤ ∑ i ∈ Finset.range (N + 1), massS R d (fun t => Icard H t = qF F ^ i) := by
        refine massS_le_finsum R d hs S _ _ (fun t ht hSt => ?_)
        obtain ⟨_, _, _, i, hi⟩ := hBB d t ((R.hRT d).1 ht)
        refine ⟨i, Finset.mem_range.2 ?_, hi⟩
        have h1 := h t ht hSt
        rw [hi] at h1
        have := (Nat.pow_le_pow_iff_right (by omega)).1 h1
        omega
    _ ≤ ∑ i ∈ Finset.range (N + 1), A0 P * ((qF F : ℝ) ^ i) ^ (k - 1) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 := hC2 d (qF F ^ i)
        rw [massE_eq R d hs] at h1
        have h2 : (0 : ℝ) ≤ A0 P * (((qF F ^ i : ℕ) : ℝ)) ^ (k - 1) := by positivity
        have h3 := (ENNReal.ofReal_le_ofReal_iff h2).1 h1
        push_cast at h3
        exact h3
    _ = A0 P * ∑ i ∈ Finset.range (N + 1), ((qF F : ℝ) ^ i) ^ (k - 1) := by rw [Finset.mul_sum]
    _ ≤ A0 P * (2 * ((qF F : ℝ) ^ N) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left (Formalism.HermitianLatticeCounting.Final.S4.geomPowers (qF F) k N hq2 hk) hA0
    _ = 2 * A0 P * ((qF F : ℝ) ^ N) ^ (k - 1) := by ring
end Formalism.L2.SG.Pf
