-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.RowTie.mem_Fi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:19.161474+00:00
-- url     : https://prove2.me/submissions/69233c01-2479-4d86-8b29-72bbc480ca7f

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Definitions.hex_5b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEmbFIff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2f.hex_74.Thm_GlobalTheory_Mem_Col2_RowTie_mem_FiC_iff
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.RowTie
variable {F E K ι : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] [Field K] [NumberField K]
  [StarRing K] [Fintype ι] {n : ℕ} (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
omit [StarRing E] [NumberField K] [StarRing K]
namespace GlobalTheory.Mem.Col2.RowTie
theorem _root_.solution {σ' : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
    (L : StepLevel F E σ' J T f bad) {e : ι → E →+* ℂ} (he : e = embAt σ emb) {lam' : ι → DomWeight n} (hl : lam = lam')
    (y : S.Cl → UPts σ' J (FiniteAdeleRing (𝓞 F) F)) (hy : Function.Bijective fun c => (Quotient.mk'' (y c) : Cls L))
    (st : ∀ c, S.Stab c →* UJ (σ' : E →+* E) J)
    (hr : ∀ c (γ : UJ (σ' : E →+* E) J), γ ∈ (st c).range ↔
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ.1 ∈ L.U.map (MulAut.conj (y c).1).toMonoidHom)
    (hst : ∀ c s, (st c s).1 = S.gam c.1 s.1)
    (hc : ∀ c (s : S.Stab c) (κ : L.U), (y c).1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (st c s).1 * (y c).1 * κ.1 →
      ((L.chi κ : ℂˣ) : ℂ) = σ ((S.chr c.1 s.1 : Kˣ) : K))
    (z : S.Cl → Fr emb σ n → ℂ) :
    z ∈ S.Fi emb σ lam ↔ (show S.Cl → Frames (gramC J e) → ℂ from z) ∈ FiC L e lam' y := by
  subst he hl
  refine Iff.trans ?_ (mem_FiC_iff L _ _ y hy _).symm
  refine forall_congr' fun c => and_congr Iff.rfl ⟨fun h γ hγ κ e zz zz' hz => ?_, fun H g => ?_⟩
  · obtain ⟨s, hs⟩ := (hr c ⟨γ, hγ⟩).2 ⟨κ.1⁻¹, inv_mem κ.2, by
      show (y c).1 * κ.1⁻¹ * (y c).1⁻¹ = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ
      rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
      exact e⟩
    have h1 : S.gam c.1 s.1 = γ := by rw [← hst, hs]
    have h2 := hc c s κ (by rw [hs]; exact e)
    revert zz zz'
    intro (zz : Fr emb σ n) (zz' : Fr emb σ n) hz
    have h4 : zz = frMul emb σ γ zz' := Subtype.ext (funext hz)
    have h3 : σ ((S.chr c.1 s.1 : Kˣ) : K) * z c (frMul emb σ (S.gam c.1 s.1)⁻¹ zz) = z c zz := congrFun (h s) zz
    have h5 : frMul emb σ γ⁻¹ zz = zz' := by rw [h4, ← frMul_mul, inv_mul_cancel, frMul_one]
    rw [h1, ← h2, h5] at h3
    exact h3.symm
  · obtain ⟨k, hk, e⟩ := (hr c (st c g)).1 ⟨g, rfl⟩
    have e' : (y c).1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (st c g).1 * (y c).1 * (⟨k⁻¹, inv_mem hk⟩ : L.U).1 := by
      rw [← e]
      show _ = (y c).1 * k * (y c).1⁻¹ * (y c).1 * k⁻¹
      group
    funext yy
    have h3 := H _ (st c g).2 _ e' yy (frMul emb σ (st c g).1⁻¹ yy) fun τ => by
      have h2 : yy = frMul emb σ (st c g).1 (frMul emb σ (st c g).1⁻¹ yy) := by
        rw [← frMul_mul, mul_inv_cancel, frMul_one]
      exact congrFun (congrArg Subtype.val h2) τ
    rw [hc c g _ e', hst] at h3
    exact h3.symm
end GlobalTheory.Mem.Col2.RowTie
