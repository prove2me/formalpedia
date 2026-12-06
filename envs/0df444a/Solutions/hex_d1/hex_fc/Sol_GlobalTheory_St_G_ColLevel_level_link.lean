-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.level_link
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:04:13.116669+00:00
-- url     : https://prove2.me/submissions/bf3d84cd-7825-4ec1-83f6-ce28c64764bf

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
import Theorems.hex_db.hex_56.Thm_GlobalTheory_St_G_ColLevel_Kset_inv
import Theorems.hex_ca.hex_f5.Thm_GlobalTheory_St_G_ColLevel_Kset_mul
import Theorems.hex_41.hex_b9.Thm_GlobalTheory_St_G_ColLevel_conj_fix
import Theorems.hex_fc.hex_d8.Thm_GlobalTheory_St_G_ColLevel_fix_cong
import Theorems.hex_3b.hex_7f.Thm_GlobalTheory_St_G_ColLevel_fmat_inv_mul
import Theorems.hex_f0.hex_f0.Thm_GlobalTheory_St_G_ColLevel_third_bwd
import Theorems.hex_09.hex_af.Thm_GlobalTheory_St_G_ColLevel_third_fwd
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_T_adelicColumnLattice_eq_spanPart_transportedFrame
import Theorems.hex_39.hex_50.Thm_GlobalTheory_T_columns_group_fixes_adelic_lattice_iff_columns_lattice
import Theorems.hex_b9.hex_e2.Thm_GlobalTheory_T_exists_coprime_projection_adelic_lattice_into_columns
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
theorem solution : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → ∀ (hK : X.LevelSubgroupCharacter) (Fr : FrQ D wt), FrLink X u wt ιA Fr → ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → (h ∈ Ku X u hK ↔ Fr.InK y.1) := by
  intro D X u wt ιA hW hι hK Fr hL h y hR
  obtain ⟨hΛ, -, hinj, -, -, hrepA⟩ := GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame D X u wt ιA hW hι
  have hrep := hrepA h y hR
  obtain ⟨c, p, hc, himg, hfix, hpL, hpe, -, -⟩ := GlobalTheory.T.exists_coprime_projection_adelic_lattice_into_columns D X u wt ιA hW hι
  have hst := GlobalTheory.T.columns_group_fixes_adelic_lattice_iff_columns_lattice D X u wt ιA hW hι h y hR
  have hcop : Nat.Coprime c X.B.g := by
    have := hc.gcd_eq
    simpa [Nat.Coprime] using this
  have hxK : X.xu u ∈ X.B.I.Kset := X.xu_K u
  have hG : ∀ (S : Set (Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F)) x,
      InModL (hat D.host.F (Mq wt)) (D.host.g 0 * D.host.g 1) S x ↔
        InModL (hat D.host.F (Mq wt)) X.B.g S x := by
    intro S x; rw [X.g_eq]
  have hh : ∀ t ∈ fixSet X u, X.B.I.fmat (h : X.B.I.Gf) *ᵥ incl X.B.I t = incl X.B.I t := h.2
  constructor
  · intro hk
    have hk' : (X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u ∈ X.K2 := hk
    obtain ⟨hκ, -, -, h3⟩ := hk'
    have hhK : (h : X.B.I.Gf) ∈ X.B.I.Kset := by
      have e : (h : X.B.I.Gf) = X.xu u * ((X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u) * (X.xu u)⁻¹ := by group
      rw [e]
      exact Kset_mul (Kset_mul hxK hκ) (Kset_inv hxK)
    obtain ⟨hs1, hs2⟩ := hst.1 hhK
    refine ⟨hs1, hs2, fun i => (hG _ _).2 ?_⟩
    exact third_fwd hι hL hΛ hinj hcop himg hfix hpL (fun a => (hpe a).1) hhK hrep
      (fun x hx => (hs1 x).1 hx) i (h3 i)
  · rintro ⟨hs1, hs2, hs3⟩
    have hhK : (h : X.B.I.Gf) ∈ X.B.I.Kset := hst.2 ⟨hs1, hs2⟩
    have hκ : (X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u ∈ X.B.I.Kset :=
      Kset_mul (Kset_mul (Kset_inv hxK) hhK) hxK
    have hgoal : (X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u ∈ X.K2 := by
      refine ⟨hκ, fun a => ?_, ?_, fun i => ?_⟩
      · have hfe : X.B.I.fmat (X.xu u) *ᵥ incl X.B.I (X.eR a) = incl X.B.I (X.eR a) := (X.xu_fix u a).1
        have hfi : X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I (X.eR a) = incl X.B.I (X.eR a) := by
          conv_lhs => rw [← hfe]
          rw [Matrix.mulVec_mulVec, fmat_inv_mul, Matrix.one_mulVec]
        have hf := conj_fix (X.xu u) (h : X.B.I.Gf) (hh (X.eR a) (Or.inl (Or.inl ⟨a, rfl⟩)))
        rw [hfi] at hf
        exact Submodule.mem_sup_right (fix_cong hκ hf (X.vectorsInLattice.1 a).1 (X.basisApprox a).1)
      · have hf := conj_fix (X.xu u) (h : X.B.I.Gf) (hh (X.zR u) (Or.inr rfl))
        obtain ⟨cz, hcz, hm⟩ := X.xu_z u
        refine Submodule.mem_sup_right (fix_cong hκ hf X.vectorsInLattice.2.1 ⟨cz, hcz, ?_⟩)
        rw [← neg_sub, smul_neg]
        exact Submodule.neg_mem _ hm
      · exact third_bwd hι hL hΛ hhK hrep i ((hG _ _).1 (hs3 i))
    exact hgoal
