-- Prove2me | solution 1 for GlobalTheory.T.symmetricPositionColumnCond_iff_congruence_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:00:49.763522+00:00
-- url     : https://prove2.me/submissions/81bf18f4-4210-4a47-88c8-97df792de742

import Mathlib
import Definitions.hex_ea.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPositionColumnCondIffCongruenceConj
import Definitions.hex_26.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymAllowed
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_75.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPositionColumnCondIffCongruenceConjStatement
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv
import Theorems.hex_c9.hex_7e.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_symm
import Theorems.hex_22.hex_e5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_mem
import Theorems.hex_4a.hex_97.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_sigA
import Theorems.hex_d9.hex_82.Thm_GlobalTheory_Mem_GroupLoc_Dual_comb
import Theorems.hex_53.hex_b1.Thm_GlobalTheory_Mem_GroupLoc_Dual_condAt_inv
import Theorems.hex_3f.hex_77.Thm_GlobalTheory_Mem_GroupLoc_Dual_coords
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_Mem_GroupLoc_Dual_fl_b
import Theorems.hex_4e.hex_d6.Thm_GlobalTheory_Mem_GroupLoc_Dual_fl_e
import Theorems.hex_95.hex_b1.Thm_GlobalTheory_Mem_GroupLoc_Dual_fl_f
import Theorems.hex_4d.hex_c5.Thm_GlobalTheory_Mem_GroupLoc_Dual_flagV_mem
import Theorems.hex_1f.hex_b1.Thm_GlobalTheory_Mem_GroupLoc_Dual_hA_adj
import Theorems.hex_bb.hex_2c.Thm_GlobalTheory_Mem_GroupLoc_Dual_hA_neg_left
import Theorems.hex_9e.hex_34.Thm_GlobalTheory_Mem_GroupLoc_Dual_modW_range
import Theorems.hex_6a.hex_0c.Thm_GlobalTheory_Mem_GroupLoc_Dual_mul_mem_wInt
import Theorems.hex_06.hex_5b.Thm_GlobalTheory_Mem_GroupLoc_Dual_one_sub_ew
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_Mem_GroupLoc_Dual_rank_eq
import Theorems.hex_ac.hex_5e.Thm_GlobalTheory_Mem_GroupLoc_Dual_sig_mem
import Theorems.hex_a0.hex_a9.Thm_GlobalTheory_Mem_GroupLoc_Dual_span_frame
import Theorems.hex_17.hex_91.Thm_GlobalTheory_Mem_GroupLoc_Dual_symmetricFlagBasisVectors_apply_centre
import Theorems.hex_17.hex_ec.Thm_GlobalTheory_Mem_SymChar_Resid_hA_bw_symVec_not_ewAt
import Theorems.hex_9e.hex_d0.Thm_GlobalTheory_Mem_SymChar_Resid_hA_bwd_symVec
import Theorems.hex_08.hex_aa.Thm_GlobalTheory_Mem_SymChar_ZPair_hA_z0_symVec
import Theorems.hex_2f.hex_00.Thm_GlobalTheory_Mem_SymChar_hA_e0_symVec
import Theorems.hex_b0.hex_6b.Thm_GlobalTheory_Mem_SymChar_hA_symVec_sub_ite_mem_wInt
import Theorems.hex_b1.hex_6f.Thm_GlobalTheory_Mem_SymChar_sigA_ew_sub_one_mem_wInt
import Theorems.hex_23.hex_c3.Thm_GlobalTheory_Mem_SymChar_smul_mem_wLf_of_mem_wInt
import Theorems.hex_74.hex_71.Thm_GlobalTheory_Mem_SymFrame_fmat_mulVec_mem_wLf
import Theorems.hex_f5.hex_ba.Thm_GlobalTheory_SumWCompare_cj_cj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf LevelP P0)
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SumWCompare
open scoped TensorProduct
namespace GlobalTheory.DimPartsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
end GlobalTheory.DimPartsCompare
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf LevelP P0)
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SumWCompare
open scoped TensorProduct
namespace GlobalTheory.DimPartsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
end GlobalTheory.DimPartsCompare
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.GroupLoc.Dual
open GlobalTheory.SeeConjRead (flagV)
open Formalism.L2.SG.Pf.unitaryCongruence GlobalTheory.Mem.SymChar GlobalTheory.Mem.SymFrame GlobalTheory.DimPartsCompare
variable {D : D7} (X : HidaSetting D)
theorem colCond_iff_condAt : ∀ (D : D7) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), (∀ x : X.B.I.E, HEq (X.ιE x) x) → (∀ kv : (Σ k : Fin 2, D.nd.PlG k), ((D.host.g kv.1 : ℕ) : 𝓞 D.host.E) ∈ (D.naut.plGw kv.1 kv.2).asIdeal) → ∀ k ∈ X.B.I.Kset, ∀ kv : (Σ k : Fin 2, D.nd.PlG k), (GlobalTheory.Mem.GroupLoc.ColCond X (D.naut.plGw kv.1 kv.2) k ↔ GlobalTheory.Mem.GroupLoc.CondAt X (D.naut.plGw kv.1 kv.2) k ∧ GlobalTheory.Mem.GroupLoc.CondAt X (GlobalTheory.DimPartsCompare.cPl (D.naut.plGw kv.1 kv.2)) k) := by
  intro D X hI hι hgs x hx kv
  have hg := hgs kv
  have hn := rank_eq D
  have hA_e0 := hA_e0_symVec D X kv hg
  have hA_z0 := ZPair.hA_z0_symVec D X kv hg
  have hA_bw := Resid.hA_bw_symVec_not_ewAt D X kv hg
  have hsig := sigA_ew_sub_one_mem_wInt D X hI hι kv hg
  generalize D.naut.plGw kv.1 kv.2 = w at *
  have hg' : ((D.host.g kv.1 : ℕ) : 𝓞 D.host.E) ∈ (cPl w).asIdeal := by rw [mem_cPl, map_natCast]; exact hg
  obtain ⟨ief, iz, ib⟩ := X.vectorsInLattice
  have hse := sigA_mem X.B.I X.ew_int

  have p1 : EwAt X w → sigA X.B.I X.ew ∈ wInt X w := fun h => by
    have := mul_mem_wInt X w hse (one_sub_ew X w kv.1 hg h)
    rwa [mul_sub, mul_one, mul_comm, X.ew_orth, sub_zero] at this
  have p2 : ¬ EwAt X w → X.ew ∈ wInt X w := fun h => by
    have := neg_mem (mul_mem_wInt X w X.ew_int (hsig h))
    rwa [mul_sub, mul_one, X.ew_orth, zero_sub, neg_neg] at this
  have q1 : EwAt X w → ∀ i, X.bwd i ∈ wLf X w := fun h i => by
    rw [X.bwd_w]; exact smul_mem_wLf_of_mem_wInt X w (p1 h) (ib i).2
  have q2 : EwAt X w → ∀ i, X.bw i ∈ wLf X (cPl w) := fun h i => by
    have := sig_mem X w (p1 h)
    rw [sigA_sigA] at this
    rw [X.bw_w]; exact smul_mem_wLf_of_mem_wInt X _ this (ib i).1
  have q3 : ¬ EwAt X w → ∀ i, X.bw i ∈ wLf X w := fun h i => by
    rw [X.bw_w]; exact smul_mem_wLf_of_mem_wInt X w (p2 h) (ib i).1
  have q4 : ¬ EwAt X w → ∀ i, X.bwd i ∈ wLf X (cPl w) := fun h i => by
    rw [X.bwd_w]; exact smul_mem_wLf_of_mem_wInt X _ (sig_mem X w (p2 h)) (ib i).2
  have hu : ∀ i, symVec X w i ∈ X.B.I.Lf :=
    flagV_mem X (fun a => (ief a).1) (fun a => (ief a).2)
      (fun a => by unfold epsW; split_ifs; exacts [(ib _).1, (ib _).2]) iz
  have hv : ∀ i, dualVec X w i ∈ X.B.I.Lf :=
    flagV_mem X (fun a => (ief a).2) (fun a => (ief a).1)
      (fun a => by unfold epsD; split_ifs; exacts [(ib _).2, (ib _).1]) (neg_mem iz)

  have hd : ∀ j i, hA X.B.I (dualVec X w j) (symVec X w i) - (if i = j then 1 else 0) ∈ wInt X w := by
    intro j i
    have hj := j.2
    unfold dualVec
    by_cases a1 : j.1 < D.R.rS
    · rw [fl_e _ _ _ _ j ⟨j.1, a1⟩ rfl]
      exact hA_symVec_sub_ite_mem_wInt D X w kv.1 hg ⟨j.1, a1⟩ i
    by_cases a2 : j.1 < D.R.rS + D.R.k
    · rw [fl_b _ _ _ _ j ⟨j.1 - D.R.rS, by omega⟩ (by simp only; omega)]
      unfold epsD
      by_cases h : EwAt X w
      · rw [if_pos h]
        have := Resid.hA_bwd_symVec D X w kv.1 hg h (one_sub_ew X w kv.1 hg h) ⟨j.1 - D.R.rS, by omega⟩ i
        rwa [show Resid.posB D ⟨j.1 - D.R.rS, by omega⟩ = j from Fin.ext (by simp only [Resid.posB]; omega)] at this
      · rw [if_neg h]
        have := hA_bw h (hsig h) (Fin.rev ⟨j.1 - D.R.rS, by omega⟩) i
        rwa [show D.R.rS + D.R.k - 1 - (Fin.rev (⟨j.1 - D.R.rS, by omega⟩ : Fin D.R.k)).1 = j.1 by
          rw [Fin.val_rev]; simp only; omega, if_congr Fin.val_inj rfl rfl] at this
    by_cases a3 : j.1 = D.R.rS + D.R.k
    · rw [symmetricFlagBasisVectors_apply_centre _ _ _ _ j a3, hA_neg_left]
      have := neg_mem (hA_z0 i)
      rw [← a3, if_congr Fin.val_inj rfl rfl] at this
      convert this using 1
      split_ifs <;> ring
    · rw [fl_f _ _ _ _ j ⟨2 * D.R.rS + D.R.k - j.1, by omega⟩ (by simp only; omega)]
      have := hA_e0 ⟨2 * D.R.rS + D.R.k - j.1, by omega⟩ i
      rwa [show 2 * D.R.rS + D.R.k - (⟨2 * D.R.rS + D.R.k - j.1, by omega⟩ : Fin D.R.rS).1 = j.1 by
          simp only; omega, if_congr Fin.val_inj rfl rfl] at this
  have hd' : ∀ i j, hA X.B.I (symVec X w i) (dualVec X w j) - (if j = i then 1 else 0) ∈ wInt X (cPl w) := by
    intro i j
    have := sig_mem X w (hd j i)
    rwa [map_sub, ← hA_symm, apply_ite (sigA X.B.I), map_one, map_zero, if_congr eq_comm rfl rfl] at this

  have su : ∀ y ∈ X.B.I.Lf, GroupLoc.ModW X w (Set.range (symVec X w)) y := fun y hy => by
    refine span_frame X w kv.1 hg _ (fun a => ?_) (fun a => ?_) ?_ (fun a => ?_) (fun a => ?_) hy
    · have := a.2
      exact modW_range X ⟨a.1, by omega⟩ (fl_e _ _ _ _ _ a rfl)
    · have := a.2
      exact modW_range X ⟨2 * D.R.rS + D.R.k - a.1, by omega⟩ (fl_f _ _ _ _ _ a (by simp only; omega))
    · exact modW_range X ⟨D.R.rS + D.R.k, by omega⟩ (symmetricFlagBasisVectors_apply_centre _ _ _ _ _ rfl)
    · have := a.2
      by_cases h : EwAt X w
      · exact modW_range X ⟨D.R.rS + a.1, by omega⟩ ((fl_b _ _ _ _ _ a rfl).trans (by rw [epsW, if_pos h]))
      · exact Submodule.mem_sup_right (q3 h a)
    · have := a.rev.2
      by_cases h : EwAt X w
      · exact Submodule.mem_sup_right (q1 h a)
      · exact modW_range X ⟨D.R.rS + a.rev.1, by omega⟩ ((fl_b _ _ _ _ _ a.rev rfl).trans
          (by rw [epsW, if_neg h]; exact congrArg X.bwd (Fin.rev_rev a)))
  have sv : ∀ y ∈ X.B.I.Lf, GroupLoc.ModW X (cPl w) (Set.range (dualVec X w)) y := fun y hy => by
    refine span_frame X _ kv.1 hg' _ (fun a => ?_) (fun a => ?_) ?_ (fun a => ?_) (fun a => ?_) hy
    · have := a.2
      exact modW_range X ⟨2 * D.R.rS + D.R.k - a.1, by omega⟩ (fl_f _ _ _ _ _ a (by simp only; omega))
    · have := a.2
      exact modW_range X ⟨a.1, by omega⟩ (fl_e _ _ _ _ _ a rfl)
    · exact neg_mem_iff.1 (modW_range X ⟨D.R.rS + D.R.k, by omega⟩ (symmetricFlagBasisVectors_apply_centre _ _ _ _ _ rfl))
    · have := a.rev.2
      by_cases h : EwAt X w
      · exact Submodule.mem_sup_right (q2 h a)
      · exact modW_range X ⟨D.R.rS + a.rev.1, by omega⟩ ((fl_b _ _ _ _ _ a.rev rfl).trans
          (by rw [epsD, if_neg h]; exact congrArg X.bw (Fin.rev_rev a)))
    · have := a.2
      by_cases h : EwAt X w
      · exact modW_range X ⟨D.R.rS + a.1, by omega⟩ ((fl_b _ _ _ _ _ a rfl).trans (by rw [epsD, if_pos h]))
      · exact Submodule.mem_sup_right (q4 h a)
  have sub_w : ∀ (w' : HeightOneSpectrum (𝓞 D.host.E)) (y : X.B.I.Gf), y ∈ X.B.I.Kset → ∀ s ∈ wLf X w',
      (X.B.I.fmat y - 1) *ᵥ s ∈ wLf X w' := fun w' y hy s hs => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_mem (fmat_mulVec_mem_wLf X w' hy hs) hs
  have main := comb (R := Formalism.MainNotions.S.IntAf X.B.I.F X.B.I.E) hn X.e0 X.f0 X.z0 X.bw (epsW X w) (epsD X w) (wLf X w)
    (wLf X (cPl w)) (fun y => (X.B.I.fmat x - 1) *ᵥ y) (fun y => (X.B.I.fmat x⁻¹ - 1) *ᵥ y)
    (Matrix.mulVec_neg _ _)
    (fun j i => hA X.B.I (dualVec X w j) ((X.B.I.fmat x - 1) *ᵥ symVec X w i) ∈ wInt X w)
    (fun i S => coords X w _ _ hu hv hd (su _ (K_sub_mv _ hx (hu i))) S)
    (fun j S => (coords X (cPl w) _ _ hv hu hd' (sv _ (K_sub_mv _ (K_inv _ hx) (hv j))) S).trans
      (forall₂_congr fun i _ => by
        rw [hA_adj]
        refine ⟨fun h => ?_, sig_mem X w⟩
        have := sig_mem X _ h
        rwa [sigA_sigA, cPl_cPl] at this))
    (by
      by_cases h : EwAt X w
      · exact Or.inl ⟨by rw [epsW, if_pos h], fun i => sub_w _ _ (K_inv _ hx) _ (q2 h i)⟩
      · exact Or.inr ⟨by rw [epsD, if_neg h], fun i => sub_w _ _ hx _ (q3 h i)⟩)
  refine Iff.trans main (and_congr Iff.rfl ⟨fun h => ?_, fun h => condAt_inv X _ hx h⟩)
  have := condAt_inv X (cPl w) (K_inv _ hx) h
  rwa [inv_inv] at this
end GlobalTheory.Mem.GroupLoc.Dual
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), (∀ x : X.B.I.E, HEq (X.ιE x) x) → (∀ kv : (Σ k : Fin 2, D.nd.PlG k), ((D.host.g kv.1 : ℕ) : 𝓞 D.host.E) ∈ (D.naut.plGw kv.1 kv.2).asIdeal) → ∀ k ∈ X.B.I.Kset, ∀ kv : (Σ k : Fin 2, D.nd.PlG k), (GlobalTheory.Mem.GroupLoc.ColCond X (D.naut.plGw kv.1 kv.2) k ↔ GlobalTheory.Mem.GroupLoc.CondAt X (D.naut.plGw kv.1 kv.2) k ∧ GlobalTheory.Mem.GroupLoc.CondAt X (GlobalTheory.DimPartsCompare.cPl (D.naut.plGw kv.1 kv.2)) k) := by
  first | exact @GlobalTheory.Mem.GroupLoc.Dual.colCond_iff_condAt | exact GlobalTheory.Mem.GroupLoc.Dual.colCond_iff_condAt | (intros; apply GlobalTheory.Mem.GroupLoc.Dual.colCond_iff_condAt <;> assumption)
