-- Prove2me | solution 1 for GlobalTheory.ZFinAssembly.finiteDimensional_span_dop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:47.89981+00:00
-- url     : https://prove2.me/submissions/e974fec6-a856-438b-9611-e87ae5d8fc30

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineMemInfPointsStatement
import Definitions.hex_a6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslateStatement
import Definitions.hex_dd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModuleFiniteRank
import Theorems.hex_fa.hex_32.Thm_GlobalTheory_ZFinAssembly_dop_lineDer
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_d4.hex_77.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_span_commutant
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ZFinAssembly
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ZFinAssembly
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (A : Submodule ℂ (GAd σ J → ℂ)) (K : Set (GAd σ J)), (∀ k ∈ K, k ∈ infPts σ J) →
    (∀ ψ ∈ A, IsSm σ J ψ) → (∀ β, IsRealLine σ J β → ∀ ψ ∈ A, lineDer β ψ ∈ A) →
    (∀ k ∈ K, ∀ ψ ∈ A, (fun x => ψ (x * k)) ∈ A) → Module.rank ℂ A ≤ Cardinal.aleph0 →
    (∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ (GAd σ J → ℂ)), StrictMono N → (∀ i, N i ≤ A) →
      (∀ i β, IsRealLine σ J β → ∀ ψ ∈ N i, lineDer β ψ ∈ N i) → (∀ i, ∀ k ∈ K, ∀ ψ ∈ N i, (fun x => ψ (x * k)) ∈ N i) →
      m ≤ L) →
    ∀ ψ₀ ∈ A, FiniteDimensional ℂ (Submodule.span ℂ {f | ∃ z, IsCentral σ J z ∧ f = dop z ψ₀}) := by
  intro F E _ _ _ _ _ σ n J A K hK hS hD hT hr ⟨L, hL⟩ ψ₀ h₀
  let S : Set (Module.End ℂ A) :=
    {s | (∃ β, ∃ hβ : IsRealLine σ J β, s = derOp A hS hD β hβ) ∨ ∃ k, ∃ hk : k ∈ K, s = trOp A k (hT k hk)}
  have hL' : ∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ A), StrictMono N →
      (∀ i, ∀ s ∈ S, ∀ x ∈ N i, s x ∈ N i) → m ≤ L := by
    refine ⟨L, fun m N hN hst => hL m (fun i => (N i).map A.subtype) (fun i j hij => lt_of_le_of_ne
      (Submodule.map_mono (hN hij).le)
      (fun e => (hN hij).ne (Submodule.map_injective_of_injective A.injective_subtype e)))
      (fun i => Submodule.map_subtype_le _ _) ?_ ?_⟩
    · intro i β hβ ψ hψ
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hψ
      exact Submodule.mem_map.2 ⟨derOp A hS hD β hβ x, hst i _ (Or.inl ⟨β, hβ, rfl⟩) x hx, rfl⟩
    · intro i k hk ψ hψ
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hψ
      exact Submodule.mem_map.2 ⟨trOp A k (hT k hk) x, hst i _ (Or.inr ⟨k, hk, rfl⟩) x hx, rfl⟩
  have hcomm : ∀ z (hz : IsCentral σ J z), ∀ s ∈ S, s * cenOp A hS hD z hz = cenOp A hS hD z hz * s := by
    rintro z hz s (⟨β, hβ, rfl⟩ | ⟨k, hk, rfl⟩) <;> refine LinearMap.ext fun x => Subtype.ext ?_
    · exact dop_lineDer hz (hS x x.2) hβ
    · exact funext fun g => (hz.2 x (hS x x.2) k (hK k hk) g).symm
  haveI := GlobalTheory.FiniteLengthCommutant.finiteDimensional_span_commutant A S hr hL' ⟨ψ₀, h₀⟩
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ {w : A | ∃ T : Module.End ℂ A,
    (∀ s ∈ S, s * T = T * s) ∧ T ⟨ψ₀, h₀⟩ = w}).map A.subtype) (Submodule.span_le.2 ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.mem_map.2 ⟨cenOp A hS hD z hz ⟨ψ₀, h₀⟩,
    Submodule.subset_span ⟨_, hcomm z hz, rfl⟩, rfl⟩
end GlobalTheory.ZFinAssembly
