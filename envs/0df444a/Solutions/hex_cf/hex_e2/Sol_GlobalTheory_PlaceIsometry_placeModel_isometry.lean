-- Prove2me | solution 1 for GlobalTheory.PlaceIsometry.placeModel_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:17:28.455422+00:00
-- url     : https://prove2.me/submissions/b4c5072c-4637-4f23-be2d-1297c1e20e4d

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_5f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSchwartzBruhatHalfIffPullbackMatrixStatement
import Definitions.hex_38.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslatesStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerModelIsometryHalfLatticeVolumeOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3e.hex_46.Thm_GlobalTheory_PlaceIsometry_exists_section
import Theorems.hex_1c.hex_d1.Thm_GlobalTheory_PlaceIsometry_integral_waves
import Theorems.hex_6b.hex_08.Thm_GlobalTheory_PlaceIsometry_ipO_translates
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PlaceTensor_base_std
import Theorems.hex_db.hex_65.Thm_GlobalTheory_PlaceTensor_base_theta
import Theorems.hex_fd.hex_7f.Thm_GlobalTheory_PlaceTensor_restrictedTensorBasePoint_norm_sq
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_SplitScalar_infPart_splitIdem
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
import Theorems.hex_09.hex_f7.Thm_GlobalTheory_T_isSchwartzBruhatHalf_iff_pullback_matrix
import Theorems.hex_c9.hex_45.Thm_GlobalTheory_T_schwartzBruhatHalf_span_modulated_translates
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_T_theta_inner_product_hermitian
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_WeilVacMove_isTheta_add
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul
import Theorems.hex_0e.hex_3b.Thm_GlobalTheory_WeilVacMove_isTheta_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceIsometry
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) μ 𝓕 → ∀ (v : FinPl D) (a : AE D), IsSplitIdem D a → ∀ (m n : ℕ) (κ : WO S T → Matrix (Fin m) (Fin n) (Fv D.host.F v)), IsCoord a (latO S T ΛS ΛT fun _ => True) κ → ∀ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm → ∀ ν : Measure (Fv D.host.F v), ν.IsAddHaarMeasure → GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n) (κ '' {t | t ∈ (latO S T ΛS ΛT fun _ => True) ∧ IsHalf a t}) ≠ 0 ∧ GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n) (κ '' {t | t ∈ (latO S T ΛS ΛT fun _ => True) ∧ IsHalf a t}) ≠ ⊤ ∧ ∀ Φ₁ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin m) (Fin n) (Fv D.host.F v)), ∀ Φ₂ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin m) (Fin n) (Fv D.host.F v)), ((GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n) (κ '' {t | t ∈ (latO S T ΛS ΛT fun _ => True) ∧ IsHalf a t})).toReal : ℂ) * ipO μ 𝓕 (Tm (pull a κ Φ₁)) (Tm (pull a κ Φ₂)) = GlobalTheory.SplitWeil.ip ν Φ₁ Φ₂ := by
  intro D ψ θ S T sS sT ΛS ΛT f₀ μ 𝓕 hB hμ v a ha m n κ hκ Tm hTm ν hν
  have hψ := base_std hB
  have hS := hB.2.2.1
  have hT := hB.2.2.2.1
  letI := GlobalTheory.LocalData.complRel v
  haveI := GlobalTheory.LocalData.isLocalField v
  haveI : BorelSpace (Fv D.host.F v) := ⟨rfl⟩
  haveI := GlobalTheory.SplitWeil.secondCountable (Fv D.host.F v)
  haveI : BorelSpace (Matrix (Fin m) (Fin n) (Fv D.host.F v)) :=
    inferInstanceAs (BorelSpace (Fin m → Fin n → Fv D.host.F v))
  haveI : (GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : SecondCountableTopology (Matrix (Fin m) (Fin n) (Fv D.host.F v)) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin n → Fv D.host.F v))
  obtain ⟨σ, h1, h2, h3⟩ := exists_section hκ
  have h4 : ∀ t, IsHalf a t → σ (κ t) = t := fun t ht => hκ.2.1.injOn (h1 _) ht (h2 _)
  have hp : ∀ Φ, pull a κ Φ ∘ σ = Φ := fun Φ => funext fun z => by
    simp only [Function.comp, pull, if_pos (h1 z), h2]
  refine ⟨(hκ.2.2.1.measure_pos _ ⟨κ 0, 0, ⟨zero_mem _, fun _ _ => mul_zero _⟩, rfl⟩).ne',
    hκ.2.2.2.measure_lt_top.ne, ?_⟩
  obtain ⟨w1, w2⟩ := GlobalTheory.T.schwartzBruhatHalf_span_modulated_translates D ψ S T ΛS ΛT hψ hS hT a ha.1 ha.2.1 (infPart_splitIdem ha)
  obtain ⟨c1, c2⟩ := GlobalTheory.T.isSchwartzBruhatHalf_iff_pullback_matrix D S T v m n a _ κ hκ
  have I := GlobalTheory.T.theta_inner_product_hermitian D ψ S T μ 𝓕 hψ hμ
  set W := {Ψ : WO S T → ℂ | ∃ x y : WO S T, IsHalf a x ∧ IsHalf (cA D a) y ∧
    Ψ = fun t => ψ (symplO S T t y) * halfInd a (latO S T ΛS ΛT fun _ => True) (t + x)} with hW
  have good : ∀ Ψ ∈ Submodule.span ℂ W, IsThetaFunO ψ S T (Tm Ψ) ∧
      Ψ ∘ σ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin m) (Fin n) (Fv D.host.F v)) := fun Ψ h => by
    induction h using Submodule.span_induction with
    | mem Ψ h =>
      obtain ⟨x, y, hx, hy, rfl⟩ := h
      obtain ⟨Φ, hΦ, e⟩ := c2 _ (w1 x y hx hy).1
      refine ⟨?_, by rw [e, hp]; exact hΦ⟩
      rw [(w1 x y hx hy).2 f₀ Tm hTm]
      exact GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ
        (GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ (base_theta hB) x) y
    | zero => exact ⟨by rw [map_zero]; exact GlobalTheory.WeilVacMove.isTheta_zero, zero_mem _⟩
    | add _ _ _ _ p q => exact ⟨by rw [map_add]; exact GlobalTheory.WeilVacMove.isTheta_add p.1 q.1, add_mem p.2 q.2⟩
    | smul c _ _ p =>
      exact ⟨by rw [map_smul]; exact GlobalTheory.WeilVacMove.isTheta_smul c p.1, Submodule.smul_mem _ c p.2⟩
  have int : ∀ Ψ ∈ Submodule.span ℂ W, ∀ Ψ' ∈ Submodule.span ℂ W,
      Integrable (fun z => Ψ (σ z) * (starRingEnd ℂ) (Ψ' (σ z))) (GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n)) :=
    fun Ψ h Ψ' h' => Continuous.integrable_of_hasCompactSupport
      ((good Ψ h).2.1.continuous.mul (Complex.continuous_conj.comp (good Ψ' h').2.1.continuous))
      (HasCompactSupport.mul_right (good Ψ h).2.2)
  have main : ∀ Ψ ∈ Submodule.span ℂ W, ∀ Ψ' ∈ Submodule.span ℂ W,
      ((GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n)
        (κ '' {t | t ∈ (latO S T ΛS ΛT fun _ => True) ∧ IsHalf a t})).toReal : ℂ) * ipO μ 𝓕 (Tm Ψ) (Tm Ψ') =
      ∫ z, Ψ (σ z) * (starRingEnd ℂ) (Ψ' (σ z)) ∂(GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n)) := fun Ψ h Ψ' h' => by
    induction h, h' using Submodule.span_induction₂ with
    | mem_mem Ψ Ψ' h h' =>
      obtain ⟨x, y, hx, hy, rfl⟩ := h
      obtain ⟨x', y', hx', hy', rfl⟩ := h'
      rw [(w1 x y hx hy).2 f₀ Tm hTm, (w1 x' y' hx' hy').2 f₀ Tm hTm,
        ipO_translates hψ hS hT ha hμ (base_theta hB) hB.2.2.2.2.2.lat (restrictedTensorBasePoint_norm_sq hB hμ) hx hx' hy hy']
      exact (integral_waves hψ hS hT ha _ h1 h2 h3 h4 hκ.2.2.1.measurableSet hx hx' hy hy').symm
    | zero_left => simp [ipO]
    | zero_right => simp [ipO]
    | add_left x y z hx hy hz p q =>
      rw [map_add, ((I _ _ (good x hx).1 (good z hz).1).2.2.2.1 _ (good y hy).1).1, mul_add, p, q,
        ← integral_add (int x hx z hz) (int y hy z hz)]
      simp only [Pi.add_apply, add_mul]
    | add_right x y z hx hy hz p q =>
      rw [map_add, ((I _ _ (good y hy).1 (good x hx).1).2.2.2.1 _ (good z hz).1).2, mul_add, p, q,
        ← integral_add (int x hx y hy) (int x hx z hz)]
      simp only [Pi.add_apply, map_add, mul_add]
    | smul_left c x y hx hy p =>
      rw [map_smul, ((I _ _ (good x hx).1 (good y hy).1).2.2.1 c).1, mul_left_comm, p, ← integral_const_mul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    | smul_right c x y hx hy p =>
      rw [map_smul, ((I _ _ (good x hx).1 (good y hy).1).2.2.1 c).2, mul_left_comm, p, ← integral_const_mul]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]
  intro Φ₁ p Φ₂ q
  rw [main _ (w2 _ (c1 _ p)) _ (w2 _ (c1 _ q))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact congrArg₂ (fun s t => s * (starRingEnd ℂ) t) (congrFun (hp Φ₁) z) (congrFun (hp Φ₂) z)
