-- Prove2me | solution 1 for GlobalTheory.Ker.LevCong.cong_of_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:37.963576+00:00
-- url     : https://prove2.me/submissions/446654b5-e0dc-41b8-8438-0f6e4dc0d968

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevel
import Theorems.hex_c4.hex_51.Thm_GlobalTheory_Ker_LevCong_map_smul_eq
import Theorems.hex_a8.hex_8c.Thm_GlobalTheory_Ker_LevCong_smul_inv_eq
import Theorems.hex_06.hex_bd.Thm_GlobalTheory_Ker_LevCong_span_ideal_smul
import Theorems.hex_69.hex_5a.Thm_GlobalTheory_Ker_LevCong_exists_smul_mem
import Theorems.hex_67.hex_df.Thm_GlobalTheory_Ker_LevCong_tmul_mem_of_mov
import Theorems.hex_59.hex_2e.Thm_GlobalTheory_Ker_LevCong_col_mem
import Theorems.hex_b8.hex_fa.Thm_GlobalTheory_Ker_LevCong_sq_mul_finPart
import Theorems.hex_84.hex_f5.Thm_GlobalTheory_Ker_LevCong_exists_idem
import Theorems.hex_a6.hex_e8.Thm_GlobalTheory_Ker_LevCong_mt_mul_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_65.hex_f0.Thm_GlobalTheory_Ker_HatLat_fT_apply
import Theorems.hex_c8.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_exists_smul_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker.LevCong
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {r : ℕ}
private theorem finG_pairA_zero_tmul {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] (β : Af K) (z : L) :
    HatLat.finG K L (pairA K 0 β ⊗ₜ[K] z) = β ⊗ₜ[K] z := by
  show (Algebra.TensorProduct.map (sndA K) (AlgHom.id K L)) (pairA K 0 β ⊗ₜ[K] z) = β ⊗ₜ[K] z
  rw [Algebra.TensorProduct.map_tmul]
  rfl
end Gen
variable {D : D7}
end GlobalTheory.Ker.LevCong
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.LevCong
variable {D : D7}
namespace GlobalTheory.Ker.LevCong
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ (Lv : SW.Level C.X) (hn : T.rank ≤ S.rank) (M : ℕ), IdemTwo Lv.w → 0 < M → (M : 𝓞 D.host.E) ∈ Lv.𝔪 → ∀ (h : GA D S) (Λ : Lt D.host.E S.rank) (g : GA D T) (L : Lt D.host.E T.rank), h ∈ GfC S → TrivAt S (Ideal.span {(M : 𝓞 D.host.F)}) h → Λ.FG → IsMov (fmtC S h) (stdL D.host.E S.rank) Λ → g ∈ GfC T → TrivAt T (C.under Lv) g → L.FG → IsMov (fmt T g) C.X.Λ L → ∀ y y' : Matrix (Fin S.rank) (Fin T.rank) D.host.E, finW S T y' - actO S T h g (finW S T y) ∈ hatA S T (tens Λ (Lv.𝔪 • L)) → ∀ k, Cong C.X Lv.𝔪 (y' k) (y k) := by
  intro D S T C Lv hn M hw hM hMm h Λ g L hh htriv hΛfg hΛmov hg gtriv hLfg hLmov y y' hy k
  unfold Formalism.IndefR.Datum.actO at hy
  have hMu : (M : 𝓞 D.host.F) ∈ C.under Lv := by
    show algebraMap (𝓞 D.host.F) (𝓞 D.host.E) (M : 𝓞 D.host.F) ∈ Lv.𝔪
    rw [map_natCast]
    exact hMm
  have hI : C.under Lv ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hMu
    exact hM.ne' (by exact_mod_cast hMu)
  obtain ⟨α, hαint, hα1, hαtriv⟩ := exists_idem (D := D) (C.under Lv) hI
  have hgE := hαtriv T (C.under Lv) g le_rfl gtriv
  have hhE := hαtriv S (Ideal.span {(M : 𝓞 D.host.F)}) h
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hMu)) htriv
  have hhiE := smul_inv_eq hhE (mt_mul_inv S h)
  have hfe : finPart D (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E)) = α ⊗ₜ[D.host.F] (1 : D.host.E) :=
    finG_pairA_zero_tmul α 1
  have hce : cA D (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E)) = pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E) := by
    show (Algebra.TensorProduct.map (AlgHom.id _ _) D.sp.cm.sig) (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hgF : (α ⊗ₜ[D.host.F] (1 : D.host.E)) • fmt T g =
      (α ⊗ₜ[D.host.F] (1 : D.host.E)) • (1 : Matrix (Fin T.rank) (Fin T.rank) (AfE D)) := by
    have h2 := map_smul_eq (finPart D) hgE
    rw [hfe] at h2
    exact h2
  have hhF : (α ⊗ₜ[D.host.F] (1 : D.host.E)) • fmtC S h =
      (α ⊗ₜ[D.host.F] (1 : D.host.E)) • (1 : Matrix (Fin S.rank) (Fin S.rank) (AfE D)) := by
    have h1 := map_smul_eq (cA D) hhE
    rw [hce] at h1
    have h2 := map_smul_eq (finPart D) h1
    rw [hfe] at h2
    exact h2
  have hΛ : ∀ v ∈ Λ, (fun i => α ⊗ₜ[D.host.F] v i) ∈
      latHat D.host.F D.host.E (stdL D.host.E S.rank : Set (Fin S.rank → D.host.E)) := fun v hv =>
    tmul_mem_of_mov (L := (stdL D.host.E S.rank : Set (Fin S.rank → D.host.E)))
      (L' := (Λ : Set (Fin S.rank → D.host.E))) hΛmov hαint hhF hv
  have hL : ∀ v ∈ L, (fun i => α ⊗ₜ[D.host.F] v i) ∈
      latHat D.host.F D.host.E (C.X.Λ : Set (Fin T.rank → D.host.E)) := fun v hv =>
    tmul_mem_of_mov (L := (C.X.Λ : Set (Fin T.rank → D.host.E)))
      (L' := (L : Set (Fin T.rank → D.host.E))) hLmov hαint hgF hv
  have e1 : ∀ z : Matrix (Fin S.rank) (Fin T.rank) D.host.E, finW S T z = HatLat.fT D.host.F 1 z := fun z => by
    ext a b
    rw [HatLat.fT_apply]
    rfl
  have e2 : hatA S T (tens Λ (Lv.𝔪 • L)) = HatLat.hatG D.host.F (tens Λ (Lv.𝔪 • L)) := by
    unfold GlobalTheory.Ker.hatA HatLat.hatG
    congr 1
  rw [e2, e1, e1] at hy
  have hcol := col_mem (L₀ := C.X.Λ) hΛ hL hy k
  have hcol' : (fun a => (α * α) ⊗ₜ[D.host.F] (y' k - y k) a) ∈
      latHat D.host.F D.host.E ((Lv.𝔪 • C.X.Λ : Lt D.host.E T.rank) : Set (Fin T.rank → D.host.E)) := by
    convert hcol using 1
    funext a
    exact (sq_mul_finPart hgE hhiE y y' a k).symm
  have hsp := span_ideal_smul C.X.Λ_span Lv.ne_bot
  have hfgm : (Lv.𝔪 • C.X.Λ).FG := Submodule.FG.smul (IsNoetherian.noetherian Lv.𝔪) C.X.Λ_fg
  obtain ⟨s, hs, hsx⟩ := exists_smul_mem (C.under Lv) (α := α * α)
    (fun v hv => by rw [map_mul, hα1 v hv, one_mul]) hfgm hsp hcol'
  refine (⟨algebraMap (𝓞 D.host.F) (𝓞 D.host.E) s, ?_, hsx⟩ : ∃ c : 𝓞 D.host.E,
    IsCoprime (Ideal.span {c}) Lv.𝔪 ∧ c • (y' k - y k) ∈ Lv.𝔪 • C.X.Λ)
  rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff]
  calc (⊤ : Ideal (𝓞 D.host.E))
      = Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (Ideal.span {s} ⊔ C.under Lv) := by
        rw [hs, Ideal.map_top]
    _ = Ideal.span {algebraMap (𝓞 D.host.F) (𝓞 D.host.E) s} ⊔
        Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (C.under Lv) := by
        rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    _ ≤ _ := sup_le_sup_left (Ideal.map_comap_le (K := Lv.𝔪)) _
end GlobalTheory.Ker.LevCong
