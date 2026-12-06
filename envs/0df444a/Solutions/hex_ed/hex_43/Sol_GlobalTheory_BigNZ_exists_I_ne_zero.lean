-- Prove2me | solution 1 for GlobalTheory.BigNZ.exists_I_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:49:01.612709+00:00
-- url     : https://prove2.me/submissions/92ed68ea-412e-4ab4-927d-fc4868ef3db0

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_6f.hex_8d.Thm_GlobalTheory_BigNZ_Fam_mem
import Theorems.hex_e3.hex_22.Thm_GlobalTheory_BigNZ_I_eq_l
import Theorems.hex_93.hex_16.Thm_GlobalTheory_BigNZ_I_zero_of_finPart
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.BigNZ
section Generic
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Pair
variable {n d : ℕ} {X : Spc F E n} {Y : Spc F E d} {M : Model σ X Y} {ψ : AddChar (AF F) ℂ}
end Pair
end Generic
end GlobalTheory.BigNZ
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
open GlobalTheory GlobalTheory.BigNZ
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
theorem solution (hM : IsMatched B G X om om' R Rf) (hc : OneConst B G X om om' R Rf) (hco : Coinv B G X om om' Rf)
    {l : ((Fin a × Fin (a + a') → AF F) → ℂ) →ₗ[ℂ] ℂ} (hla : l ∈ (adeleClass F).adm _)
    (hl : ∀ Φ ∈ schA F _, l Φ = G.M.I om Φ 1) :
    ∃ f ∈ G.M.Pol B.ψ B.emb, ∃ φ, IsFinPart G.M X.T φ ∧ G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) ≠ 0 := by
  by_contra! h0
  refine hc.2.2 0 (fun Φ Φ' hm x => ?_) rfl
  obtain ⟨-, m, m', g, f, s, g', f', s', h1, -, rfl, -, h2⟩ := hm
  have hx : l ∘ₗ om (1, x) ∈ (adeleClass F).adm _ := hM.triple.weil.isUSplitting.adm _ _ hla
  choose Tl hTl using fun i => hx (g i) (h1 i).1
  have hs : ∀ f : Fin m → SInf F _, ∑ i, pureA F (f i) (g i) ∈ schA F (Fin a × Fin (a + a')) := fun f =>
    Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨f i, g i, (h1 i).1, rfl⟩
  have key : ∀ f : Fin m → SInf F _, G.M.I om (∑ i, pureA F (f i) (g i)) x = ∑ i, Tl i (f i) := fun f => by
    rw [I_eq_l hM.triple hl (hs f), ← LinearMap.comp_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => hTl i (f i)
  have h3 : ∀ k, ∑ i, Tl i (s k i) = 0 := fun k => by
    obtain ⟨T, hT, p, p', f₁, φ, f₁', φ', h4, -, e, -⟩ := (h2 k).2
    rw [← key, I_eq_l hM.triple hl (hs _), e, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h5 : IsFinPart G.M (X.T ∪ T) (φ i) := ⟨(h4 i).2.1, fun v hv => (h4 i).2.2 v fun h => hv (Finset.mem_union_right _ h)⟩
    rw [← I_eq_l hM.triple hl (h5.fam.mem hM.triple.geo.hM _), I_zero_of_finPart hM hc hco hl (h4 i).1 (h0 _ (h4 i).1) T _ h5]
    rfl
  have h4 : Tendsto (fun k => ∑ i, Tl i (s k i)) atTop (𝓝 (∑ i, Tl i (f i))) :=
    tendsto_finset_sum _ fun i _ => ((Tl i).continuous.tendsto _).comp (h1 i).2
  simp only [h3] at h4
  rw [key, zero_mul]
  exact (tendsto_nhds_unique tendsto_const_nhds h4).symm
