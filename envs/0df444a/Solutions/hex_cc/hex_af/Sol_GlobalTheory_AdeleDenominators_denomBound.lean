-- Prove2me | solution 1 for GlobalTheory.AdeleDenominators.denomBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:20:30.126417+00:00
-- url     : https://prove2.me/submissions/68941547-d3c7-44bc-a262-da4baf235e47

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulApply
import Theorems.hex_5e.hex_44.Thm_GlobalTheory_AdeleDenominators_family_den
import Theorems.hex_55.hex_65.Thm_GlobalTheory_AdeleDenominators_exists_nat_mem
import Theorems.hex_74.hex_33.Thm_GlobalTheory_AdeleDenominators_exists_nat_smul_mem
import Theorems.hex_68.hex_2c.Thm_GlobalTheory_AdeleDenominators_column_expand
import Theorems.hex_3a.hex_6b.Thm_GlobalTheory_AdeleDenominators_natCast_mul_apply
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_ee.hex_8a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_finHt_mulSupport_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.AdeleDenominators
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdeleDenominators
theorem _root_.solution (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) :
    GlobalTheory.SmoothForms.DenomBound θ V := by
  classical
  obtain ⟨A, hA0, hA⟩ := exists_nat_mem D.host.AA (Formalism.L2.Pj.AA_ne_zero Formalism.IndefR.Fin.factPrincipalDatum D)
  set b := Module.finBasis D.host.F D.host.E with hb
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℕ, 0 < B ∧ ∀ j k, ((B : D.host.E) * b k) • V.frame j ∈ V.L0 := by
    choose m hm0 hm using fun p : Fin V.rank × Fin (Module.finrank D.host.F D.host.E) =>
      exists_nat_smul_mem V.L0 V.standardTuple_isLattice.span_eq_top (b p.2 • V.frame p.1)
    refine ⟨∏ p, m p, Finset.prod_pos fun p _ => hm0 p, fun j k => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (j, k)), Nat.cast_mul, mul_assoc, mul_smul, mul_smul,
      Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (hm (j, k)) _
  refine ⟨A * B, Fintype.card (Fin V.rank × Fin V.rank × Fin (Module.finrank D.host.F D.host.E)), fun g => ?_⟩
  obtain ⟨N, hN0, hN1, hN⟩ := family_den
    (fun p : Fin V.rank × Fin V.rank × Fin (Module.finrank D.host.F D.host.E) =>
      GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finCoord D (Formalism.MainNotions.StandardLattice.finMat D.sp.cm.sig V.gram g⁻¹ p.1 p.2.1) p.2.2)
    (fun v => GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finHt V v g) (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finHt_mulSupport_finite V g)
    (fun v => le_max_left _ _)
    (fun p v => le_max_of_le_right (le_max_of_le_right (Finset.le_sup (f := fun p : Fin V.rank × Fin V.rank × Fin (Module.finrank D.host.F D.host.E) =>
      ‖evalV D.host.F v (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finCoord D (Formalism.MainNotions.StandardLattice.finMat D.sp.cm.sig V.gram g⁻¹ p.1 p.2.1) p.2.2)‖₊)
      (Finset.mem_univ p))))
  refine ⟨A * (B * N), by positivity, ?_, fun i => ?_⟩
  · have h1 : (∏ᶠ v, GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finHt V v g) ≤ GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.height θ V g :=
      le_mul_of_one_le_left' (Finset.one_le_prod' fun _ _ => le_max_left _ _)
    have h2 : (N : ℝ≥0) ≤ GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.height θ V g ^ _ := hN1.trans (pow_le_pow_left' h1 _)
    have h3 : (N : ℝ) ≤ (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.height θ V g : ℝ) ^
        Fintype.card (Fin V.rank × Fin V.rank × Fin (Module.finrank D.host.F D.host.E)) := by exact_mod_cast h2
    push_cast
    rw [← mul_assoc]
    gcongr
  · refine Submodule.subset_span ⟨A, hA, Pi.single i ((B * N : ℕ) : D.host.E), ?_, ?_⟩
    · refine ⟨(finHom V g⁻¹).1.mulVec (Formalism.L2.Pj.finVec V (Pi.single i ((B * N : ℕ) : D.host.E))), ?_, ?_⟩
      · have hz : (finHom V g⁻¹).1.mulVec (Formalism.L2.Pj.finVec V (Pi.single i ((B * N : ℕ) : D.host.E))) =
            ∑ j, ∑ k, fun l => ((N : Af D.host.F) *
              GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finCoord D (Formalism.MainNotions.StandardLattice.finMat D.sp.cm.sig V.gram g⁻¹ j i) k) ⊗ₜ[D.host.F]
              V.frame.repr (((B : D.host.E) * b k) • V.frame j) l :=
          column_expand b V.frame (Formalism.MainNotions.StandardLattice.finMat D.sp.cm.sig V.gram g⁻¹) i B N
        rw [hz]
        refine sum_mem fun j _ => sum_mem fun k _ => AddSubgroup.subset_closure ⟨_, fun v => ?_, _, hB j k, rfl⟩
        rw [natCast_mul_apply]; exact hN (j, i, k) v
      · rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
          Matrix.one_mulVec]
    · rw [← Pi.single_smul, smul_eq_mul, ← Nat.cast_mul]
end GlobalTheory.AdeleDenominators
