-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.DM.exists_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:55.451008+00:00
-- url     : https://prove2.me/submissions/5cf24139-8da4-4f52-a907-941eb5fcd504

import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Definitions.hex_d0.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_UnitaryGroupInverseFormula
import Theorems.hex_f7.hex_b6.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_continuous_Phi
import Theorems.hex_4e.hex_1b.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_Phi_surj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0b.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_dense_pts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.Krd.DM
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (hcm : IsCMExt F E σ) (τ : E →+* ℂ) {ε : ℤˣ} {ζ : ℂ} (hζ : ε = -1 ∧ ζ = 1 ∨ ε = 1 ∧ ζ = Complex.I) {O : Set (GR n)}
    (hO : IsOpen O) {y : GR n} (hy : y ∈ O) :
    ∃ (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) (hX : InU (Qc n ε)ᵀ (X.map τ)), Phi hζ ⟨X.map τ, hX⟩ ∈ O := by
  obtain ⟨h0, rfl⟩ := Phi_surj hζ y
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 (hO.preimage (continuous_Phi hζ))
  have h0V : h0.1 ∈ V := by
    have : h0 ∈ Subtype.val ⁻¹' V := by rw [hVe]; exact hy
    exact this
  obtain ⟨X, hXV, hXU⟩ := dense_pts hcm τ ε hV h0V h0.2
  refine ⟨X, hXU, ?_⟩
  have : (⟨X.map τ, hXU⟩ : {h : M2 n // InU (Qc n ε)ᵀ h}) ∈ Subtype.val ⁻¹' V := hXV
  rw [hVe] at this
  exact this
end PositivityTheory.SiegelWeilFormula.Krd.DM
