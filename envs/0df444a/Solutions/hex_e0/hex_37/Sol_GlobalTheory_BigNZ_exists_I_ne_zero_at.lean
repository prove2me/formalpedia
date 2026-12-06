-- Prove2me | solution 1 for GlobalTheory.BigNZ.exists_I_ne_zero_at
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:22:53.558138+00:00
-- url     : https://prove2.me/submissions/385f9a69-3753-49d2-aaee-e244fdcf4bef

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_d6.hex_ac.Thm_GlobalTheory_BigNZ_Fam_acts
import Theorems.hex_6f.hex_8d.Thm_GlobalTheory_BigNZ_Fam_mem
import Theorems.hex_e3.hex_22.Thm_GlobalTheory_BigNZ_I_eq_l
import Theorems.hex_1c.hex_ab.Thm_GlobalTheory_BigNZ_I_om
import Theorems.hex_47.hex_5a.Thm_GlobalTheory_BigNZ_conj_mem_UAt
import Theorems.hex_ed.hex_43.Thm_GlobalTheory_BigNZ_exists_I_ne_zero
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
    (hl : ∀ Φ ∈ schA F _, l Φ = G.M.I om Φ 1)
    (hrat : ∀ γ ∈ ratU σ G.W.J, ∀ Φ ∈ schA F _, thetaSum F (om (1, γ) Φ) = thetaSum F Φ) {v : Pl F} (hv : v ∈ X.T)
    (hloc : ∀ k ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∃ φ₁ ∈ SB _, Acts (evFin F v) (om (1, k)) φ φ₁)
    (hsa : ∀ s : UA σ G.W.J, (mat s).det = 1 → s ∈ closure {x | ∃ γ ∈ ratU σ G.W.J, ∃ k ∈ UAt σ G.W (evFin F v), x = γ * k})
    {H : Set (UA σ G.W.J)} (hH : ∀ x, ∃ s, ∃ g ∈ H, (mat s).det = 1 ∧ x = s * g) :
    ∃ f ∈ G.M.Pol B.ψ B.emb, ∃ φ, IsFinPart G.M X.T φ ∧ ∃ g ∈ H, G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) g ≠ 0 := by
  by_contra! h0
  obtain ⟨f, hf, φ, hφ, hne⟩ := exists_I_ne_zero hM hc hco hla hl
  have hG := hM.triple.geo.hM
  have hΦ := hφ.fam.mem hG f
  refine hne (funext fun x => ?_)
  obtain ⟨s, g, hg, hs, rfl⟩ := hH x
  have hcont : Continuous fun y : UA σ G.W.J => G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) (y * g) := by
    simp only [I_eq_l hM.triple hl hΦ]
    exact (hM.triple.weil.isUSplitting.cont l hla _ hΦ).comp (continuous_const.prodMk (continuous_mul_right g))
  refine closure_minimal (t := {y | G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) (y * g) = 0}) ?_
    (isClosed_eq hcont continuous_const) (hsa s hs)
  rintro _ ⟨γ, hγ, k, hk, rfl⟩
  obtain ⟨φ₁, h1, ha⟩ := hloc _ (conj_mem_UAt hk g) (φ v) (hφ.1 v)
  have e1 := hφ.fam.acts hG f (hφ.1 v) ha
  rw [Function.update_eq_self] at e1
  have e2 := h0 f hf _ (hφ.update hv h1) g hg
  rw [← e1, I_om] at e2
  refine Eq.trans ?_ e2
  refine integral_congr_ae (.of_forall fun u => ?_)
  have e3 : ((u, γ * k * g) : UA σ G.V.J × UA σ G.W.J) = (1, γ) * (u, g * (g⁻¹ * k * g)) := by
    simp [mul_assoc]
  simp only [theta]
  rw [e3, map_mul, Module.End.mul_apply, hrat γ hγ _ (hM.triple.weil.isUSplitting.pres _ _ hΦ)]
