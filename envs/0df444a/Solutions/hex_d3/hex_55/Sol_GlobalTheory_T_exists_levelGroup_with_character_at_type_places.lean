-- Prove2me | solution 1 for GlobalTheory.T.exists_levelGroup_with_character_at_type_places
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:22:16.010929+00:00
-- url     : https://prove2.me/submissions/0d747896-c646-4955-a887-1f24e78b7c50

import Mathlib
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_49.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlacesStatement
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Theorems.hex_08.hex_07.Thm_Formalism_L2_NX_inLevG_one
import Theorems.hex_bb.hex_62.Thm_Formalism_L2_NX_inParah_one
import Theorems.hex_23.hex_97.Thm_GlobalTheory_LevGChar_detT_coe
import Theorems.hex_9b.hex_18.Thm_GlobalTheory_LevGChar_detT_mul_of
import Theorems.hex_33.hex_74.Thm_GlobalTheory_LevGChar_detT_res
import Theorems.hex_75.hex_25.Thm_GlobalTheory_LevGChar_det_uniTri
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_LevGChar_gU_eq
import Theorems.hex_05.hex_c2.Thm_GlobalTheory_LevGChar_gU_one
import Theorems.hex_a6.hex_51.Thm_GlobalTheory_LevGChar_gU_val
import Theorems.hex_10.hex_0d.Thm_GlobalTheory_LevGChar_glOf_mul
import Theorems.hex_1b.hex_99.Thm_GlobalTheory_LevGChar_i_detT_cong
import Theorems.hex_f7.hex_39.Thm_GlobalTheory_LevGChar_i_detT_one
import Theorems.hex_bf.hex_70.Thm_GlobalTheory_LevGChar_i_redMat_mul
import Theorems.hex_95.hex_c3.Thm_GlobalTheory_LevGChar_i_red_zero
import Theorems.hex_3f.hex_f8.Thm_GlobalTheory_LevGChar_isUnit_int
import Theorems.hex_a6.hex_08.Thm_GlobalTheory_LevGChar_levG_of_cong
import Theorems.hex_9f.hex_ff.Thm_GlobalTheory_LevGChar_locM_cong
import Theorems.hex_62.hex_3b.Thm_GlobalTheory_LevGChar_locM_triv
import Theorems.hex_63.hex_c8.Thm_GlobalTheory_LevGChar_mulSingle_mem_U
import Theorems.hex_6d.hex_10.Thm_GlobalTheory_LevGChar_psiUnitT_mul
import Theorems.hex_c1.hex_e8.Thm_GlobalTheory_LevGChar_red_intLift
import Theorems.hex_cd.hex_35.Thm_GlobalTheory_LevGChar_tame_mul
import Theorems.hex_e7.hex_75.Thm_GlobalTheory_LevGChar_tame_one
import Theorems.hex_35.hex_2e.Thm_GlobalTheory_LevGChar_uniTri_red
import Theorems.hex_b0.hex_d9.Thm_ReciprocityTheory_Aut_SplitPlace_w_under
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Res
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
end Res
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Res
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
end Res
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Res
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
end Res
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Res
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
end Res
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Res
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
end Res
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Res
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
end Res
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Res
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
end Res
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section ResProofs
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
theorem i_detT_mul (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (r : ℕ) (x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) :
    NX.InParah v r x → NX.InParah v r y → Valued.v (NX.detT r (x * y) - NX.detT r x * NX.detT r y) < 1 := by
  intro hx hy
  rw [← detT_coe r (x * y) (int_mul hx.1 hy.1), ← detT_coe r x hx.1, ← detT_coe r y hy.1]
  have e : ((NX.detT r (intM (x * y) (int_mul hx.1 hy.1)) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) -
      ((NX.detT r (intM x hx.1) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) * ((NX.detT r (intM y hy.1) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) =
      ((NX.detT r (intM (x * y) (int_mul hx.1 hy.1)) - NX.detT r (intM x hx.1) * NX.detT r (intM y hy.1) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) := by
    push_cast; rfl
  rw [e, ← res_zero, map_sub, map_mul, detT_res, detT_res, detT_res, resM_mul hx.1 hy.1, detT_mul_of (bt_parah hx), sub_self]
end ResProofs
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Glob
variable (D : D7) (T : TwR D.LL0 D.nd)
variable (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ)
variable (i : T.Tw) (k : ℕ) (b : Bool) (kv : Σ kk : Fin 2, D.nd.PlG kk) (s : SplitPlace D.host.E)
    (red : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E) →+* ZMod (D.host.g kv.1))
    (τ : (ZMod (D.host.g kv.1))ˣ →* (FractionRing (T.O i))ˣ)
open Classical
theorem gU_mul
    (hred : ∀ z : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E),
      Valued.v (z : s.v.adicCompletion (maximalRealSubfield D.host.E)) < 1 → red z = 0)
    (x y : Matrix (Fin D.R.nV) (Fin D.R.nV) (s.v.adicCompletion (maximalRealSubfield D.host.E)))
    (hx : NX.InLevG s.v D.R.r x) (hy : NX.InLevG s.v D.R.r y)
    (hdx : Valued.v (NX.detT D.R.r x) = 1) (hdy : Valued.v (NX.detT D.R.r y) = 1) :
    gU D T θ i k b kv s red τ (x * y) = gU D T θ i k b kv s red τ x * gU D T θ i k b kv s red τ y := by
  have hMxy : NX.redMat s.v red (NX.topR (Nat.le_add_right D.R.r D.R.t : D.R.r ≤ D.R.nV) (x * y)) =
      NX.redMat s.v red (NX.topR (Nat.le_add_right D.R.r D.R.t : D.R.r ≤ D.R.nV) x) *
        NX.redMat s.v red (NX.topR (Nat.le_add_right D.R.r D.R.t : D.R.r ≤ D.R.nV) y) :=
    i_redMat_mul _ s.v red hred x y hx.1 hy.1
  have tx := uniTri_red (Nat.le_add_right D.R.r D.R.t : D.R.r ≤ D.R.nV) red hred x hx
  have ty := uniTri_red (Nat.le_add_right D.R.r D.R.t : D.R.r ≤ D.R.nV) red hred y hy
  have hg := glOf_mul _ _ (by rw [det_uniTri tx]; exact isUnit_one) (by rw [det_uniTri ty]; exact isUnit_one)
  have hix : NX.detT D.R.r x ∈ s.v.adicCompletionIntegers (maximalRealSubfield D.host.E) := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hdx]
  have hiy : NX.detT D.R.r y ∈ s.v.adicCompletionIntegers (maximalRealSubfield D.host.E) := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hdy]
  have ex : NX.intLift s.v (NX.detT D.R.r x) = ⟨_, hix⟩ := by rw [NX.intLift, dif_pos hix]
  have ey : NX.intLift s.v (NX.detT D.R.r y) = ⟨_, hiy⟩ := by rw [NX.intLift, dif_pos hiy]
  have hxy : red (NX.intLift s.v (NX.detT D.R.r (x * y))) =
      red (NX.intLift s.v (NX.detT D.R.r x)) * red (NX.intLift s.v (NX.detT D.R.r y)) := by
    rw [ex, ey, ← map_mul]
    exact red_intLift red hred _ (by simpa using i_detT_mul s.v D.R.r x y hx.1 hy.1)
  have hux : IsUnit (red (NX.intLift s.v (NX.detT D.R.r x))) := by rw [ex]; exact (isUnit_int hdx hix).map red
  have huy : IsUnit (red (NX.intLift s.v (NX.detT D.R.r y))) := by rw [ey]; exact (isUnit_int hdy hiy).map red
  have huxy : IsUnit (red (NX.intLift s.v (NX.detT D.R.r (x * y)))) := by rw [hxy]; exact hux.mul huy
  have e : huxy.unit = hux.unit * huy.unit := Units.ext (by simp [hxy])
  have hp := psiUnitT_mul D T θ i b (mulSingle_mem_U D kv _ tx) (mulSingle_mem_U D kv _ ty)
  rw [gU_eq D T θ i k b kv s red τ _ huxy, gU_eq D T θ i k b kv s red τ _ hux, gU_eq D T θ i k b kv s red τ _ huy, hMxy, hg,
    Pi.mulSingle_mul]
  erw [hp]
  rw [e, map_mul τ, MonoidHom.map_mul, MonoidHom.map_mul]
  exact mul_mul_mul_comm _ _ _ _
end Glob
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Reformulated
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end Reformulated
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Reformulated
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end Reformulated
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Reformulated
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end Reformulated
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Reformulated
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end Reformulated
end GlobalTheory.LevGChar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
theorem levGroup_exists : ∀ (D : D7) (T : TwR D.LL0 D.nd) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ)
    (i : T.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Q : Finset (PlE D.host)) (ψ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (T.Ok i k)ˣ)
    (QP DP : Finset (PlE D.host)) (sp : PlE D.host → SplitPlace D.host.E)
    (redG : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk),
      (sp (NX.pG D kv)).v.adicCompletionIntegers (maximalRealSubfield D.host.E) →+* ZMod (D.host.g kv.1)),
    (∀ P, (P ∈ QP ∨ P ∈ DP ∨ ∃ kv, P = NX.pG D kv) → (sp P).w = P) →
    (∀ P P', (P ∈ QP ∨ P ∈ DP ∨ ∃ kv, P = NX.pG D kv) → (P' ∈ QP ∨ P' ∈ DP ∨ ∃ kv, P' = NX.pG D kv) →
      (sp P).v = (sp P').v → P = P') →
    (∀ P ∈ QP, P ∉ DP) → (∀ kv, NX.pG D kv ∉ QP ∧ NX.pG D kv ∉ DP) → (∀ kv kv', NX.pG D kv = NX.pG D kv' → kv = kv') →
    QP ⊆ Q → DP ⊆ T.pD i →
    (∀ P ∈ QP, (∀ u u' : 𝓞 D.host.E, u ∉ P.asIdeal → u' ∉ P.asIdeal →
        NX.tameVal ψ P 1 (u * u') = NX.tameVal ψ P 1 u * NX.tameVal ψ P 1 u') ∧
      ∀ u u' : 𝓞 D.host.E, u ∉ P.asIdeal → u - u' ∈ P.asIdeal → NX.tameVal ψ P 1 u = NX.tameVal ψ P 1 u') →
    (∀ P ∈ DP, (∀ u u' : 𝓞 D.host.E, u ∉ P.asIdeal → u' ∉ P.asIdeal →
        NX.tameVal (T.delta i) P (if b then 1 else -1) (u * u') =
          NX.tameVal (T.delta i) P (if b then 1 else -1) u * NX.tameVal (T.delta i) P (if b then 1 else -1) u') ∧
      ∀ u u' : 𝓞 D.host.E, u ∉ P.asIdeal → u - u' ∈ P.asIdeal →
        NX.tameVal (T.delta i) P (if b then 1 else -1) u = NX.tameVal (T.delta i) P (if b then 1 else -1) u') →
    ∃ (J : Subgroup (GAf D.host.E D.R.nV)) (χ : J →* (FractionRing (T.Ok i k))ˣ),
      (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong D.host.E D.R.nV N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) ∧
      NX.HypOutsideF J χ (badVT D T i Q) ∧
      (∀ κ : GAf D.host.E D.R.nV, κ ∈ J ↔ κ ∈ Umax D.host.E D.R.nV ∧
        (∀ kv, NX.InLevG (sp (NX.pG D kv)).v D.R.r (NX.locM (sp (NX.pG D kv)) κ)) ∧
        (∀ P ∈ QP, NX.InParah (sp P).v D.R.r (NX.locM (sp P) κ)) ∧
        (∀ P ∈ DP, NX.InParah (sp P).v D.R.r (NX.locM (sp P) κ))) ∧
      ∀ κ (h : κ ∈ J), ((χ ⟨κ, h⟩ : (FractionRing (T.Ok i k))ˣ) : FractionRing (T.Ok i k)) =
        (∏ kv : (Σ kk : Fin 2, D.nd.PlG kk), gValT D T θ i k b kv (sp (NX.pG D kv)) (redG kv) (tauT D T i j b kv)
          (NX.locM (sp (NX.pG D kv)) κ)) *
        (∏ P ∈ QP, algebraMap (T.Ok i k) (FractionRing (T.Ok i k))
          (NX.tameVal ψ P 1 (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ)))).1) *
        (∏ P ∈ DP, baseCoeffToExtFractionRing D T i k (NX.tameVal (T.delta i) P (if b then 1 else -1)
          (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ)))).1) := by
  intro D T θ i j b k Q ψ QP DP sp redG hsw hinj hQD hG hGinj hQP hDP hψ hδ
  classical
  have hred : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk),
      ∀ z : (sp (NX.pG D kv)).v.adicCompletionIntegers (maximalRealSubfield D.host.E),
      Valued.v (z : (sp (NX.pG D kv)).v.adicCompletion (maximalRealSubfield D.host.E)) < 1 → redG kv z = 0 := by
    intro kv z hz
    haveI : Fact (D.host.g kv.1).Prime := ⟨D.host.g_prime kv.1⟩
    exact i_red_zero _ (redG kv) z hz
  have hdet : ∀ (s : SplitPlace D.host.E) (κ : GAf D.host.E D.R.nV), κ ∈ Umax D.host.E D.R.nV →
      NX.InParah s.v D.R.r (NX.locM s κ) → Valued.v (NX.detT D.R.r (NX.locM s κ)) = 1 := fun s κ hU hp =>
    i_detT_one _ _ _ (NX.locM s κ⁻¹) (by rw [← locM_mul, mul_inv_cancel, locM_one]) (locM_int s (inv_mem hU)) hp
  have hmul : ∀ κ κ' : levJ D sp QP DP,
      chiU D T θ i j b k ψ QP DP sp redG ((κ * κ' : levJ D sp QP DP) : GAf D.host.E D.R.nV) =
        chiU D T θ i j b k ψ QP DP sp redG κ * chiU D T θ i j b k ψ QP DP sp redG κ' := by
    rintro ⟨κ, h1, h2, h3, h4⟩ ⟨κ', h1', h2', h3', h4'⟩
    have hA : (∏ kv : (Σ kk : Fin 2, D.nd.PlG kk), gU D T θ i k b kv (sp (NX.pG D kv)) (redG kv) (tauT D T i j b kv)
        (NX.locM (sp (NX.pG D kv)) (κ * κ'))) =
        (∏ kv : (Σ kk : Fin 2, D.nd.PlG kk), gU D T θ i k b kv (sp (NX.pG D kv)) (redG kv) (tauT D T i j b kv)
          (NX.locM (sp (NX.pG D kv)) κ)) *
        (∏ kv : (Σ kk : Fin 2, D.nd.PlG kk), gU D T θ i k b kv (sp (NX.pG D kv)) (redG kv) (tauT D T i j b kv)
          (NX.locM (sp (NX.pG D kv)) κ')) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun kv _ => ?_
      rw [locM_mul]
      exact gU_mul D T θ i k b kv _ _ _ (hred kv) _ _ (h2 kv) (h2' kv) (hdet _ _ h1 (h2 kv).1) (hdet _ _ h1' (h2' kv).1)
    have hB : (∏ P ∈ QP, Units.map (algebraMap (T.Ok i k) (FractionRing (T.Ok i k))).toMonoidHom
        (NX.tameVal ψ P 1 (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) (κ * κ')))))) =
        (∏ P ∈ QP, Units.map (algebraMap (T.Ok i k) (FractionRing (T.Ok i k))).toMonoidHom
          (NX.tameVal ψ P 1 (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ))))) *
        (∏ P ∈ QP, Units.map (algebraMap (T.Ok i k) (FractionRing (T.Ok i k))).toMonoidHom
          (NX.tameVal ψ P 1 (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ'))))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun P hP => ?_
      rw [← MonoidHom.map_mul, locM_mul]
      congr 1
      exact tame_mul (sp P) P (hsw P (Or.inl hP)) (fun u => NX.tameVal ψ P 1 u) (hψ P hP).1 (hψ P hP).2
        (hdet _ _ h1 (h3 P hP)) (hdet _ _ h1' (h3' P hP)) (i_detT_mul _ _ _ _ (h3 P hP) (h3' P hP))
    have hC : (∏ P ∈ DP, Units.map (baseCoeffToExtFractionRing D T i k).toMonoidHom
        (NX.tameVal (T.delta i) P (if b then 1 else -1) (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) (κ * κ')))))) =
        (∏ P ∈ DP, Units.map (baseCoeffToExtFractionRing D T i k).toMonoidHom
          (NX.tameVal (T.delta i) P (if b then 1 else -1) (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ))))) *
        (∏ P ∈ DP, Units.map (baseCoeffToExtFractionRing D T i k).toMonoidHom
          (NX.tameVal (T.delta i) P (if b then 1 else -1) (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ'))))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun P hP => ?_
      rw [← MonoidHom.map_mul, locM_mul]
      congr 1
      exact tame_mul (sp P) P (hsw P (Or.inr (Or.inl hP))) (fun u => NX.tameVal (T.delta i) P (if b then 1 else -1) u)
        (hδ P hP).1 (hδ P hP).2 (hdet _ _ h1 (h4 P hP)) (hdet _ _ h1' (h4' P hP)) (i_detT_mul _ _ _ _ (h4 P hP) (h4' P hP))
    show chiU D T θ i j b k ψ QP DP sp redG (κ * κ') =
      chiU D T θ i j b k ψ QP DP sp redG κ * chiU D T θ i j b k ψ QP DP sp redG κ'
    unfold chiU
    rw [hA, hB, hC]
    ac_rfl
  have hone : ∀ κ : GAf D.host.E D.R.nV,
      (∀ kv a b, Valued.v (NX.locM (sp (NX.pG D kv)) κ a b - (1 : Matrix (Fin D.R.nV) (Fin D.R.nV)
        ((sp (NX.pG D kv)).v.adicCompletion (maximalRealSubfield D.host.E))) a b) < 1) →
      (∀ P ∈ QP, ∀ a b, Valued.v (NX.locM (sp P) κ a b - (1 : Matrix (Fin D.R.nV) (Fin D.R.nV)
        ((sp P).v.adicCompletion (maximalRealSubfield D.host.E))) a b) < 1) →
      (∀ P ∈ DP, ∀ a b, Valued.v (NX.locM (sp P) κ a b - (1 : Matrix (Fin D.R.nV) (Fin D.R.nV)
        ((sp P).v.adicCompletion (maximalRealSubfield D.host.E))) a b) < 1) →
      chiU D T θ i j b k ψ QP DP sp redG κ = 1 := by
    intro κ hg hq hd
    unfold chiU
    rw [Finset.prod_eq_one (fun kv _ => gU_one D T θ i k b kv _ _ _ (hred kv) _ (hg kv)),
      Finset.prod_eq_one (fun P hP => ?_), Finset.prod_eq_one (fun P hP => ?_), one_mul, one_mul]
    · have e := tame_one (sp P) P (hsw P (Or.inr (Or.inl hP))) (fun u => NX.tameVal (T.delta i) P (if b then 1 else -1) u)
        (hδ P hP).1 (hδ P hP).2 (i_detT_cong _ D.R.r _ (hd P hP))
      beta_reduce at e
      rw [e, map_one]
    · have e := tame_one (sp P) P (hsw P (Or.inl hP)) (fun u => NX.tameVal ψ P 1 u) (hψ P hP).1 (hψ P hP).2
        (i_detT_cong _ D.R.r _ (hq P hP))
      beta_reduce at e
      rw [e, map_one]
  refine ⟨levJ D sp QP DP, MonoidHom.mk' (fun κ => chiU D T θ i j b k ψ QP DP sp redG κ) hmul, ?_, ?_,
    fun κ => Iff.rfl, ?_⟩
  · have hpos : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)), 0 < Ideal.absNorm v.asIdeal := fun v =>
      Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hmem : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))) (N : ℕ), Ideal.absNorm v.asIdeal ∣ N →
        (N : 𝓞 (maximalRealSubfield D.host.E)) ∈ v.asIdeal := fun v N h =>
      Ideal.mem_of_dvd _ (Nat.cast_dvd_cast h) (Ideal.absNorm_mem _)
    refine ⟨(∏ kv : (Σ kk : Fin 2, D.nd.PlG kk), Ideal.absNorm (sp (NX.pG D kv)).v.asIdeal) *
        ((∏ P ∈ QP, Ideal.absNorm (sp P).v.asIdeal) * (∏ P ∈ DP, Ideal.absNorm (sp P).v.asIdeal)),
      Nat.mul_pos (Finset.prod_pos fun _ _ => hpos _)
        (Nat.mul_pos (Finset.prod_pos fun _ _ => hpos _) (Finset.prod_pos fun _ _ => hpos _)), fun κ hκ => ?_⟩
    have cg : ∀ kv, ∀ a b, Valued.v (NX.locM (sp (NX.pG D kv)) κ a b - (1 : Matrix (Fin D.R.nV) (Fin D.R.nV)
        ((sp (NX.pG D kv)).v.adicCompletion (maximalRealSubfield D.host.E))) a b) < 1 := fun kv =>
      locM_cong _ (hmem _ _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ kv)) _)) κ hκ
    have cq : ∀ P ∈ QP, ∀ a b, Valued.v (NX.locM (sp P) κ a b - (1 : Matrix (Fin D.R.nV) (Fin D.R.nV)
        ((sp P).v.adicCompletion (maximalRealSubfield D.host.E))) a b) < 1 := fun P hP =>
      locM_cong _ (hmem _ _ (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ hP) _) _)) κ hκ
    have cd : ∀ P ∈ DP, ∀ a b, Valued.v (NX.locM (sp P) κ a b - (1 : Matrix (Fin D.R.nV) (Fin D.R.nV)
        ((sp P).v.adicCompletion (maximalRealSubfield D.host.E))) a b) < 1 := fun P hP =>
      locM_cong _ (hmem _ _ (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hP) _) _)) κ hκ
    have hJ : κ ∈ levJ D sp QP DP := ⟨hκ.1, fun kv => levG_of_cong _ _ (cg kv),
      fun P hP => (levG_of_cong _ _ (cq P hP)).1, fun P hP => (levG_of_cong _ _ (cd P hP)).1⟩
    exact ⟨hJ, hone κ cg cq cd⟩
  · intro κ hκ
    have hover : ∀ P, (P ∈ QP ∨ P ∈ DP ∨ ∃ kv, P = NX.pG D kv) → (sp P).v ∈ badVT D T i Q := by
      intro P hP
      have hw := (sp P).w_under
      rw [hsw P hP] at hw
      refine ⟨P, hw, ?_⟩
      rcases hP with hP | hP | ⟨kv, rfl⟩
      · exact Or.inl (hQP hP)
      · exact Or.inr (Or.inr (hDP hP))
      · exact Or.inr (Or.inl ⟨kv.1, D.naut.plGw_over kv.1 kv.2⟩)
    have hl : ∀ P, (P ∈ QP ∨ P ∈ DP ∨ ∃ kv, P = NX.pG D kv) → NX.locM (sp P) κ = 1 := fun P hP =>
      locM_triv (sp P) hκ (hover P hP)
    have h1 : ∀ (s : SplitPlace D.host.E) (x : Matrix (Fin D.R.nV) (Fin D.R.nV) (s.v.adicCompletion (maximalRealSubfield D.host.E))),
        x = 1 → ∀ a b, Valued.v (x a b - (1 : Matrix (Fin D.R.nV) (Fin D.R.nV)
          (s.v.adicCompletion (maximalRealSubfield D.host.E))) a b) < 1 := by
      rintro s x rfl a b
      simp
    refine ⟨⟨fun h => h.1, fun hU => ⟨hU, fun kv => ?_, fun P hP => ?_, fun P hP => ?_⟩⟩, fun hJ => ?_⟩
    · rw [hl _ (Or.inr (Or.inr ⟨kv, rfl⟩))]; exact NX.inLevG_one _ _
    · rw [hl _ (Or.inl hP)]; exact NX.inParah_one _ _
    · rw [hl _ (Or.inr (Or.inl hP))]; exact NX.inParah_one _ _
    · exact hone κ (fun kv => h1 _ _ (hl _ (Or.inr (Or.inr ⟨kv, rfl⟩)))) (fun P hP => h1 _ _ (hl _ (Or.inl hP)))
        (fun P hP => h1 _ _ (hl _ (Or.inr (Or.inl hP))))
  · intro κ h
    show ((chiU D T θ i j b k ψ QP DP sp redG κ : (FractionRing (T.Ok i k))ˣ) : FractionRing (T.Ok i k)) = _
    unfold chiU
    simp only [Units.val_mul, Units.coe_prod, gU_val, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
end GlobalTheory.LevGChar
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : TwR D.LL0 D.nd) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ)
    (i : T.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Q : Finset (PlE D.host)) (ψ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (T.Ok i k)ˣ)
    (QP DP : Finset (PlE D.host)) (sp : PlE D.host → SplitPlace D.host.E)
    (redG : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk),
      (sp (NX.pG D kv)).v.adicCompletionIntegers (maximalRealSubfield D.host.E) →+* ZMod (D.host.g kv.1)),
    (∀ P, (P ∈ QP ∨ P ∈ DP ∨ ∃ kv, P = NX.pG D kv) → (sp P).w = P) →
    (∀ P P', (P ∈ QP ∨ P ∈ DP ∨ ∃ kv, P = NX.pG D kv) → (P' ∈ QP ∨ P' ∈ DP ∨ ∃ kv, P' = NX.pG D kv) →
      (sp P).v = (sp P').v → P = P') →
    (∀ P ∈ QP, P ∉ DP) → (∀ kv, NX.pG D kv ∉ QP ∧ NX.pG D kv ∉ DP) → (∀ kv kv', NX.pG D kv = NX.pG D kv' → kv = kv') →
    QP ⊆ Q → DP ⊆ T.pD i →
    (∀ P ∈ QP, (∀ u u' : 𝓞 D.host.E, u ∉ P.asIdeal → u' ∉ P.asIdeal →
        NX.tameVal ψ P 1 (u * u') = NX.tameVal ψ P 1 u * NX.tameVal ψ P 1 u') ∧
      ∀ u u' : 𝓞 D.host.E, u ∉ P.asIdeal → u - u' ∈ P.asIdeal → NX.tameVal ψ P 1 u = NX.tameVal ψ P 1 u') →
    (∀ P ∈ DP, (∀ u u' : 𝓞 D.host.E, u ∉ P.asIdeal → u' ∉ P.asIdeal →
        NX.tameVal (T.delta i) P (if b then 1 else -1) (u * u') =
          NX.tameVal (T.delta i) P (if b then 1 else -1) u * NX.tameVal (T.delta i) P (if b then 1 else -1) u') ∧
      ∀ u u' : 𝓞 D.host.E, u ∉ P.asIdeal → u - u' ∈ P.asIdeal →
        NX.tameVal (T.delta i) P (if b then 1 else -1) u = NX.tameVal (T.delta i) P (if b then 1 else -1) u') →
    ∃ (J : Subgroup (GAf D.host.E D.R.nV)) (χ : J →* (FractionRing (T.Ok i k))ˣ),
      (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong D.host.E D.R.nV N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) ∧
      NX.HypOutsideF J χ (badVT D T i Q) ∧
      (∀ κ : GAf D.host.E D.R.nV, κ ∈ J ↔ κ ∈ Umax D.host.E D.R.nV ∧
        (∀ kv, NX.InLevG (sp (NX.pG D kv)).v D.R.r (NX.locM (sp (NX.pG D kv)) κ)) ∧
        (∀ P ∈ QP, NX.InParah (sp P).v D.R.r (NX.locM (sp P) κ)) ∧
        (∀ P ∈ DP, NX.InParah (sp P).v D.R.r (NX.locM (sp P) κ))) ∧
      ∀ κ (h : κ ∈ J), ((χ ⟨κ, h⟩ : (FractionRing (T.Ok i k))ˣ) : FractionRing (T.Ok i k)) =
        (∏ kv : (Σ kk : Fin 2, D.nd.PlG kk), gValT D T θ i k b kv (sp (NX.pG D kv)) (redG kv) (tauT D T i j b kv)
          (NX.locM (sp (NX.pG D kv)) κ)) *
        (∏ P ∈ QP, algebraMap (T.Ok i k) (FractionRing (T.Ok i k))
          (NX.tameVal ψ P 1 (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ)))).1) *
        (∏ P ∈ DP, baseCoeffToExtFractionRing D T i k (NX.tameVal (T.delta i) P (if b then 1 else -1)
          (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ)))).1) := by
  first | exact @GlobalTheory.LevGChar.levGroup_exists | exact GlobalTheory.LevGChar.levGroup_exists | (intros; apply GlobalTheory.LevGChar.levGroup_exists <;> assumption)
