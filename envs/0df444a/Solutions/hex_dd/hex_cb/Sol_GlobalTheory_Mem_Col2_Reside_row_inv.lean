-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.row_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T05:02:06.182586+00:00
-- url     : https://prove2.me/submissions/7b5ece98-66dd-45b6-b42b-9d2bbf040852

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_5b.hex_af.Thm_GlobalTheory_Mem_Col2_Reside_incl_mul_inv_mul
import Theorems.hex_ab.hex_41.Thm_GlobalTheory_Mem_Col2_Reside_mem_dual
import Theorems.hex_5c.hex_1e.Thm_GlobalTheory_Mem_Col2_Reside_last_of_fT
import Theorems.hex_0e.hex_da.Thm_GlobalTheory_Mem_Col2_Reside_int_of_maps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_29.hex_a2.Thm_Formalism_L2_Col_rll_inv_entry
import Theorems.hex_44.hex_20.Thm_Formalism_L2_Col_rll_mulVec_single
import Theorems.hex_43.hex_fb.Thm_Formalism_L2_Col_rll_sigV_incl
import Theorems.hex_31.hex_2b.Thm_Formalism_L2_Col_rll_sigV_mem
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_0c.hex_e8.Thm_Formalism_L2_Herm_mem_dual
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
variable {M : Type} [AddCommGroup M] [Module (Formalism.BasicNotions.intV E v) M] (fT : baseDualV hc n ST v →ₗ[Formalism.BasicNotions.intV E v] M)
  (hL : ∀ x : baseDualV hc n ST v, x.1 ∈ latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseLb E n ST) → fT x = 0)
include hL
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution {P : Pl E} (hcardP : (Nat.card (𝓞 E ⧸ P.asIdeal)).Prime) (huniq : ∀ Q ∈ ST, IsOver v Q → Q = P)
    (hne : fT ≠ 0) (hq : ∀ m : M, (⟨ιv (star pE), rll_incl_int v (cO E π)⟩ : 𝒪v) • m = 0) {g : GL (Fin n) Rv}
    (hU : g ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F))
    (hS : g ∈ stabGL (latS (F := F) (v.adicCompletion F) 𝒪v (baseLb E n ST)))
    (hF : g ∈ stabFun (baseDualV hc n ST v) fT) : rowLocalCondition n π v g⁻¹ := by
  have hFi := Subgroup.inv_mem _ hF
  have hSi := Subgroup.inv_mem _ hS
  refine ⟨int_of_maps hc n v h (fun z hz => (hSi z).1 hz) (fun z hz => (hFi.1 z).1 hz), fun j => ?_⟩
  obtain ⟨hg, hf⟩ := hF
  have hw : (Pi.single (lastIdx n) (ιv (star pE)⁻¹) : Fin n → Rv) ∈ baseDualV hc n ST v := by
    rw [mem_dual hc n v h]
    refine ⟨fun i hi => by rw [Pi.single_eq_of_ne hi]; exact zero_mem _, ?_⟩
    rw [Pi.single_eq_same, ← map_mul, mul_inv_cancel₀ h.star_ne_zero, map_one]
    exact one_mem _
  let w : baseDualV hc n ST v := ⟨_, hw⟩
  let y : baseDualV hc n ST v := ⟨(g : Matrix (Fin n) (Fin n) Rv) *ᵥ w.1, (hg w.1).1 w.2⟩
  have hy0 : fT (y - w) = 0 := by rw [map_sub, hf w, sub_self]
  have hj : (y - w).1 j ∈ 𝒪v := by
    by_cases hjl : j = lastIdx n
    · subst hjl
      exact last_of_fT hc n v h fT hL hcardP huniq hne hq _ hy0
    · exact ((mem_dual hc n v h _).1 (y - w).2).1 j hjl
  have e0 : (y - w).1 j = ((g : Matrix (Fin n) (Fin n) Rv) j (lastIdx n) - (1 : Matrix (Fin n) (Fin n) Rv) j (lastIdx n)) * ιv (star pE)⁻¹ := by
    show ((g : Matrix (Fin n) (Fin n) Rv) *ᵥ (Pi.single (lastIdx n) (ιv (star pE)⁻¹) : Fin n → Rv)) j -
      (Pi.single (lastIdx n) (ιv (star pE)⁻¹) : Fin n → Rv) j = _
    rw [rll_mulVec_single, _root_.sub_mul]
    congr 1
    by_cases hjl : j = lastIdx n
    · subst hjl
      rw [Pi.single_eq_same, Matrix.one_apply_eq, one_mul]
    · rw [Pi.single_eq_of_ne hjl, Matrix.one_apply_ne hjl, zero_mul]
  set s := (y - w).1 j with hs
  have e1 : (g : Matrix (Fin n) (Fin n) Rv) j (lastIdx n) - (1 : Matrix (Fin n) (Fin n) Rv) j (lastIdx n) = ιv (star pE) * s := by
    rw [e0, mul_comm _ (ιv (star pE)⁻¹), incl_mul_inv_mul v h.star_ne_zero]
  refine ⟨sigR hc.sig (v.adicCompletion F) s, rll_sigV_mem hc v hj, ?_⟩
  have e2 : ((g⁻¹ : GL (Fin n) Rv) : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j =
      sigR hc.sig (v.adicCompletion F) ((g : Matrix (Fin n) (Fin n) Rv) j (lastIdx n)) := rll_inv_entry hc n v hU _ _
  have e3 : (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j =
      sigR hc.sig (v.adicCompletion F) ((1 : Matrix (Fin n) (Fin n) Rv) j (lastIdx n)) := by
    by_cases hjl : j = lastIdx n
    · subst hjl
      rw [Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne hjl, Matrix.one_apply_ne (Ne.symm hjl), map_zero]
  rw [e2, e3, ← map_sub, e1, map_mul, rll_sigV_incl, star_star]
end GlobalTheory.Mem.Col2.Reside
