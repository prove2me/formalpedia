-- Prove2me | solution 1 for Formalism.L2.SG.Pf.sum_wt_mul_massS_le_inv_pow_mul_total_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:00:05.510304+00:00
-- url     : https://prove2.me/submissions/614bca79-275c-46dd-976d-058eb9235655

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_de.hex_50.Thm_Formalism_L2_SG_Pf_massE_eq
import Theorems.hex_ab.hex_48.Thm_Formalism_L2_SG_Pf_massS_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ba.hex_cf.Thm_Formalism_MainNotions_BridgeLemma_massS_nonneg
import Theorems.hex_6d.hex_e6.Thm_Formalism_MainNotions_BridgeLemma_mu_nonneg
import Theorems.hex_a6.hex_96.Thm_Formalism_MainNotions_BridgeLemma_nn_eq
import Theorems.hex_ae.hex_b1.Thm_Formalism_MainNotions_BridgeLemma_wt_nonneg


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
theorem _root_.solution {k : ℕ} {R : Reps P} {d0 : Datum P} (hC1 : MassBoundLevelSets k R d0) (hH : 1 ≤ P.Hp) (Ds : Finset R.RD)
    (off : ∀ d : R.RD, d ∉ Ds → R.RT d.1 = ∅) (summ : ∀ d : R.RD, Summable (fun t : R.RT d.1 => mu P t.1))
    (β : ℕ) (hβ : 1 ≤ β) (S : Term V M r → Prop) (h : ∀ (d : Datum P), ∀ t ∈ R.RT d, S t → be H t = β) :
    ∑ d : Ds, Datum.wt d0 d.1.1 * massS R d.1.1 S ≤
      A1 P * ((β : ℝ) ^ (k - 1))⁻¹ * ∑ d : Ds, Datum.wt d0 d.1.1 * ∑' t : R.RT d.1.1, mu P t.1 := by
  have hA : 0 ≤ A1 P * ((β : ℝ) ^ (k - 1))⁻¹ := by
    unfold A1
    have : (0 : ℝ) ≤ P.Hp := by linarith
    positivity
  have hle : ∑ d : Ds, Datum.wt d0 d.1.1 * massS R d.1.1 S ≤
      ∑ d : Ds, Datum.wt d0 d.1.1 * massS R d.1.1 (fun t => be H t = β) := by
    refine Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg _ _))
    exact massS_mono R d.1.1 (summ d.1) (fun t ht hS => h _ t ht hS)
  refine le_trans hle ?_
  have key := hC1 β hβ
  have e1 : ∑' d : R.RD, ENNReal.ofReal (Datum.wt d0 d.1) * massE R d.1 (fun t => be H t = β) =
      ENNReal.ofReal (∑ d : Ds, Datum.wt d0 d.1.1 * massS R d.1.1 (fun t => be H t = β)) := by
    rw [tsum_eq_sum (s := Ds) (fun d hd => by
        have e3 : massE R d.1 (fun t => be H t = β) = 0 := by
          unfold massE
          have e2 : IsEmpty {t // t ∈ R.RT d.1 ∧ be H t = β} :=
            ⟨fun t => (Set.ext_iff.1 (off d hd) t.1).1 t.2.1⟩
          rw [tsum_empty]
        rw [e3, mul_zero]),
      Finset.sum_coe_sort Ds (fun d : R.RD => Datum.wt d0 d.1 * massS R d.1 (fun t => be H t = β)),
      ENNReal.ofReal_sum_of_nonneg (fun d _ => mul_nonneg (wt_nonneg _ _) (massS_nonneg _ _ _))]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [ENNReal.ofReal_mul (wt_nonneg _ _), massE_eq R d.1 (summ d) _]
  rw [e1, nn_eq R d0 Ds off summ, ← ENNReal.ofReal_mul hA] at key
  have hX : 0 ≤ ∑ d : Ds, Datum.wt d0 d.1.1 * ∑' t : R.RT d.1.1, mu P t.1 :=
    Finset.sum_nonneg (fun d _ => mul_nonneg (wt_nonneg _ _) (tsum_nonneg (fun _ => mu_nonneg _)))
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hX)).1 key
end Formalism.L2.SG.Pf
