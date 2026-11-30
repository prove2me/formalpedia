-- Prove2me | solution 1 for GlobalTheory.EtC.Tens.cycle_loc_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:20.018061+00:00
-- url     : https://prove2.me/submissions/4413a034-aa3c-40b3-a9c8-5b23f4a280ce

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_f9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatEtaleSheafPreservesLocalExactnessStatement
import Definitions.hex_68.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplex
import Theorems.hex_b0.hex_73.Thm_GlobalTheory_EtC_Tens_res_d
import Theorems.hex_8e.hex_61.Thm_GlobalTheory_EtC_Tens_d_d
import Theorems.hex_95.hex_74.Thm_GlobalTheory_EtC_Tens_upper_apply
import Theorems.hex_7f.hex_8b.Thm_GlobalTheory_EtC_Tens_upper_of
import Theorems.hex_7b.hex_e4.Thm_GlobalTheory_EtC_Tens_d_upper_low
import Theorems.hex_cd.hex_ea.Thm_GlobalTheory_EtC_Tens_d_upper_edge
import Theorems.hex_89.hex_92.Thm_GlobalTheory_EtC_Sec_eq_zero_of_isZero
import Theorems.hex_76.hex_5a.Thm_GlobalTheory_EtC_tensor_eq_zero_left
import Theorems.hex_27.hex_0a.Thm_GlobalTheory_EtC_tensor_eq_zero_right
import Theorems.hex_ff.hex_ba.Thm_GlobalTheory_EtC_Tens_res_apply
import Theorems.hex_68.hex_3a.Thm_GlobalTheory_EtC_Tens_res_comp
import Theorems.hex_62.hex_3b.Thm_GlobalTheory_EtC_rTensor_res_comm
import Theorems.hex_ce.hex_70.Thm_GlobalTheory_EtC_loc_calculus
import Theorems.hex_ff.hex_c5.Thm_GlobalTheory_T_etaleSheaf_shortComplex_exact_iff_locally
import Theorems.hex_99.hex_51.Thm_GlobalTheory_T_tensor_flat_etaleSheaf_preserves_local_exactness
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
open scoped DirectSum TensorProduct
namespace GlobalTheory.EtC
namespace Tens
theorem _root_.solution {C J : Cx R} (a b : ℤ) [C.IsStrictlyGE a] [J.IsStrictlyGE b]
    (hJ : ∀ t, FlatS (J.X t)) (hC : C.Acyclic) (w : ℤ) (U : Scheme.{0}) (x : Tens C J U (w + 1))
    (hx : Tens.d C J U (w + 1) x = 0) :
    Loc U fun V g => ∃ y : Tens C J V w, Tens.d C J V w y = Tens.res g (w + 1) x := by
  obtain ⟨L_all, L_mono, -, -, L_trans, -, -⟩ := loc_calculus
  let P : ℤ → Prop := fun n => ∀ (U : Scheme.{0}) (x : Tens C J U (w + 1)), Tens.upper n x = x →
    Tens.d C J U (w + 1) x = 0 → Loc U fun V g => ∃ y : Tens C J V w, Tens.d C J V w y = Tens.res g (w + 1) x
  have base : P (w + 2 - a) := by
    intro U x hu _
    have hx0 : x = 0 := by
      refine DFinsupp.ext fun p => ?_
      rw [← hu, Tens.upper_apply]
      split_ifs with hp
      · have hs : p.1.1 < a := by have := p.2; omega
        exact tensor_eq_zero_left (fun m => Sec.eq_zero_of_isZero (C.isZero_of_isStrictlyGE a p.1.1 hs) m) _
      · rfl
    refine L_all _ _ fun V g => ⟨0, ?_⟩
    rw [hx0, map_zero, map_zero]
  have step : ∀ n, P (n + 1) → P n := by
    intro n ih U x hu hdx
    have hedge : LinearMap.rTensor _ ((C.d (w - n + 1) (w - n + 1 + 1)).hom.app (op U)).hom
        (x ⟨(w - n + 1, n), by simp only; omega⟩) = 0 := by
      have := Tens.d_upper_edge C J U (w + 1) n (w - n + 1) (by omega) x
      rw [hu, hdx] at this
      exact this.symm
    have hexact : ∀ (U : Scheme.{0}) (b : Sec (C.X (w - n + 1)) U), Sec.map (C.d (w - n + 1) (w - n + 1 + 1)) b = 0 →
        Loc U fun V k => ∃ a : Sec (C.X (w - n)) V, Sec.map (C.d (w - n) (w - n + 1)) a = Sec.res k b :=
      (GlobalTheory.T.etaleSheaf_shortComplex_exact_iff_locally R (C.sc' (w - n) (w - n + 1) (w - n + 1 + 1))).mp
        ((C.exactAt_iff' (w - n) (w - n + 1) (w - n + 1 + 1) (by simp) (by simp)).mp (hC (w - n + 1)))
    have hloc : Loc U fun V k => LinearMap.rTensor _ ((C.d (w - n + 1) (w - n + 1 + 1)).hom.app (op V)).hom
        (TensorProduct.map ((C.X (w - n + 1)).obj.map k.op).hom ((J.X n).obj.map k.op).hom
          (x ⟨(w - n + 1, n), by simp only; omega⟩)) = 0 :=
      L_all _ _ fun V k => by rw [rTensor_res_comm, hedge, map_zero]
    have hrow := GlobalTheory.T.tensor_flat_etaleSheaf_preserves_local_exactness R (J.X n) (hJ n) (C.d (w - n) (w - n + 1)) (C.d (w - n + 1) (w - n + 1 + 1))
      (C.d_comp_d _ _ _) hexact U _ hloc
    apply L_trans
    refine L_mono _ _ _ hrow ?_
    rintro V k ⟨y0, hy0⟩
    let y : Tens C J V w := DirectSum.of (fun q : {q : ℤ × ℤ // q.1 + q.2 = w} =>
      Sec (C.X q.1.1) V ⊗[ULift.{1} R] Sec (J.X q.1.2) V) ⟨(w - n, n), by simp only; omega⟩ y0
    have hyu : Tens.upper n y = y := by
      simp only [y]
      rw [Tens.upper_of, if_pos le_rfl]
    let x' : Tens C J V (w + 1) := Tens.res k (w + 1) x - Tens.d C J V w y
    have hx'd : Tens.d C J V (w + 1) x' = 0 := by
      simp only [x', map_sub, ← Tens.res_d, hdx, map_zero, Tens.d_d, sub_zero]
    have hx'u : Tens.upper (n + 1) x' = x' := by
      refine DFinsupp.ext fun q => ?_
      rw [Tens.upper_apply]
      split_ifs with hq
      · rfl
      symm
      show (Tens.res k (w + 1) x - Tens.d C J V w y) q = 0
      rw [DFinsupp.sub_apply]
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp (not_le.mp hq)) with hlt | heq
      · rw [Tens.res_apply, ← hu, Tens.upper_apply, if_neg (by omega), map_zero, ← hyu,
          Tens.d_upper_low C J V w n _ q hlt, sub_zero]
      · obtain ⟨⟨s', t'⟩, hq'⟩ := q
        simp only at heq hq'
        subst heq
        obtain rfl : s' = w - t' + 1 := by omega
        rw [Tens.res_apply, ← hyu, Tens.d_upper_edge C J V w t' (w - t') (by omega) y]
        simp only [y]
        rw [DirectSum.of_eq_same, sub_eq_zero]
        exact hy0.symm
    refine L_mono _ _ _ (ih V x' hx'u hx'd) ?_
    rintro W m ⟨z, hz⟩
    refine ⟨z + Tens.res m w y, ?_⟩
    rw [map_add, hz, Tens.res_comp, ← Tens.res_d]
    simp only [x', map_sub, sub_add_cancel]
  have hall : ∀ k : ℕ, P (w + 2 - a - k) := by
    intro k
    induction k with
    | zero => simpa using base
    | succ k ih =>
      have e : w + 2 - a - ((k + 1 : ℕ) : ℤ) + 1 = w + 2 - a - (k : ℤ) := by push_cast; ring
      exact step _ (e ▸ ih)
  refine hall (w + 2 - a - b).toNat U x ?_ hx
  refine DFinsupp.ext fun p => ?_
  rw [Tens.upper_apply]
  split_ifs with hp
  · rfl
  · have ht : p.1.2 < b := by omega
    exact (tensor_eq_zero_right (fun m => Sec.eq_zero_of_isZero (J.isZero_of_isStrictlyGE b p.1.2 ht) m) _).symm
end Tens
end GlobalTheory.EtC
