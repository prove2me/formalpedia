-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Iwa.selfDual_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:01:23.995558+00:00
-- url     : https://prove2.me/submissions/72ff58d8-0776-4343-a30c-0dcd4ba2abfa

import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalAnisotropicPairPlaneMatricesFacts
import Definitions.hex_74.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryRationalDiagonalHomBijective
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_a4.hex_c8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstLoc
import Mathlib
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_f4.hex_3d.Thm_GlobalTheory_AdelicU_SelfDual_hform_col
import Theorems.hex_f3.hex_8c.Thm_GlobalTheory_AdelicU_SelfDual_latLoc_dualGlob
import Theorems.hex_06.hex_00.Thm_GlobalTheory_AdelicU_SelfDual_map_mulVec_inclR
import Theorems.hex_a8.hex_ef.Thm_GlobalTheory_AdelicU_SelfDual_mem_dualLoc_iff_of_frame
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}
omit [NumberField E]
private theorem portHelper4d2dd0a1ae21 {v : HeightOneSpectrum (𝓞 F)} {a : Fv F v} (ha : a ∈ v.adicCompletionIntegers F) (x : 𝓞 E) :
    a ⊗ₜ[F] (x : E) ∈ intLoc F E v := AddSubgroup.subset_closure ⟨a, ha, x, rfl⟩
end Lattice
end GlobalTheory.AdelicU
end
end


section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}
omit [NumberField E]
private theorem portHelper23af0732036a {L : Submodule (𝓞 E) (Fin n → E)} {v : HeightOneSpectrum (𝓞 F)} {a : Fv F v}
    (ha : a ∈ v.adicCompletionIntegers F) {x : Fin n → E} (hx : x ∈ L) :
    (fun i => a ⊗ₜ[F] x i) ∈ latLoc F L v := AddSubgroup.subset_closure ⟨a, ha, x, hx, rfl⟩
end Lattice
end GlobalTheory.AdelicU
end
end


section
noncomputable section
namespace PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThK PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
private theorem portHelpera56ad0bddffe {t : F} (h : v.valuation F t ≤ 1) : algebraMap F (Fv F v) t ∈ v.adicCompletionIntegers F := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v t).trans_le h
end PositivityTheory.ThKG.Loc.Iwa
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
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThK PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}

theorem solution {J₀ : Matrix (Fin n) (Fin n) E} (hd : J₀.det ≠ 0) {L : Submodule (𝓞 E) (Fin n → E)}
    (hL : L.IsLattice E) (h1 : ∀ y ∈ L, ∀ x ∈ L, inclR (Fv F v) (hE σ J₀ x y) ∈ intLoc F E v) {s : 𝓞 F} (hs : s ∉ v.asIdeal)
    (h2 : ∀ y ∈ SelfDual.dualGlob σ J₀ L, algebraMap F E s • y ∈ L) : IsSelfDualAt σ J₀ L v := by
  refine le_antisymm (fun y hy => ?_) ?_
  · induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a, ha, y, hy, rfl⟩ := hz
      obtain ⟨k, S, Φ, e1, hS, hΦ⟩ := SelfDual.exists_frame L hL
      have : (fun i => inclR (Fv F v) (y i)) ∈ dualLoc σ J₀ L v := (SelfDual.mem_dualLoc_iff_of_frame e1 hS hΦ v _).2 fun j => by
        rw [SelfDual.map_mulVec_inclR, ← SelfDual.hform_col]
        exact h1 y hy _ (hS j)
      have h3 := (dualLoc σ J₀ L v).smul_mem ⟨_, GlobalTheory.AdelicU.portHelper4d2dd0a1ae21 ha (1 : 𝓞 E)⟩ this
      convert h3 using 1
      funext i
      change _ = (a ⊗ₜ[F] ((1 : 𝓞 E) : E)) * ((1 : Fv F v) ⊗ₜ[F] y i)
      simp
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | neg a _ ha => exact neg_mem ha
  · rw [← SelfDual.latLoc_dualGlob hd hL]
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a, ha, y, hy, rfl⟩ := hz
      have hv1 : v.valuation F (s : F) = 1 := (HeightOneSpectrum.valuation_eq_one_iff_notMem v (K := F)).2 hs
      have hs0 : (s : F) ≠ 0 := fun h => by simp [h] at hv1
      have hi : algebraMap F (Fv F v) (s : F)⁻¹ ∈ v.adicCompletionIntegers F := PositivityTheory.ThKG.Loc.Iwa.portHelpera56ad0bddffe (by rw [map_inv₀, hv1, inv_one])
      have h3 := GlobalTheory.AdelicU.portHelper23af0732036a (mul_mem ha hi) (h2 y hy)
      convert h3 using 2 with i
      rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
        mul_comm a, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs0, map_one, one_mul]
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | neg a _ ha => exact neg_mem ha
