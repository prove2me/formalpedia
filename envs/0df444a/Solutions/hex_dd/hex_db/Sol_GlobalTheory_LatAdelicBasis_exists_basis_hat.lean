-- Prove2me | solution 1 for GlobalTheory.LatAdelicBasis.exists_basis_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:44:53.116974+00:00
-- url     : https://prove2.me/submissions/86e4b39a-9ac5-4882-ab3b-9cb4b1541fcb

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegral
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Theorems.hex_99.hex_80.Thm_GlobalTheory_LatAdelicBasis_exists_glued
import Theorems.hex_fd.hex_3e.Thm_GlobalTheory_LatAdelicBasis_exists_level
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LatAdelicBasis_exists_gl
import Theorems.hex_20.hex_8b.Thm_GlobalTheory_LatAdelicBasis_left_mem
import Theorems.hex_9a.hex_27.Thm_GlobalTheory_LatAdelicBasis_right_mem
import Theorems.hex_5e.hex_8a.Thm_GlobalTheory_LatAdelicBasis_mem_hat_iff
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_27.hex_5f.Thm_GlobalTheory_AdLat_RootNear_exists_idem
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatAdelicBasis
open NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LatAdelicBasis
theorem _root_.solution {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) :
    ∃ β : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F), ∀ z : Fin n → GlobalTheory.AdLat.RA F E,
      z ∈ GlobalTheory.AdLat.hat F (L : Set (Fin n → E)) ↔
        ∀ i, ((β⁻¹).val *ᵥ fun a => Algebra.TensorProduct.comm F (FiniteAdeleRing (𝓞 F) F) E (z a)) i ∈
          Formalism.L2.Herm.intAf F E := by
  obtain ⟨N, hN, h1, h2⟩ := exists_level L hfg hsp
  obtain ⟨k, γ, hk, h3, h4⟩ := exists_gl L hfg hsp N hN
  obtain ⟨e, f, hee, hef, hun⟩ :=
    GlobalTheory.AdLat.RootNear.exists_idem (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletionIntegers F) N
  obtain ⟨a, b, hab⟩ : IsCoprime (k : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) N :=
    Nat.Coprime.cast hk
  obtain ⟨w, hw⟩ := (hun (-b)).exists_right_inv
  have heu : e * k * (a * w) = e := by
    linear_combination e * w * hab + e * hw + N * b * w * hee
  let ψ : (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) →+* E ⊗[F] FiniteAdeleRing (𝓞 F) F :=
    (Algebra.TensorProduct.includeRight : FiniteAdeleRing (𝓞 F) F →ₐ[F] _).toRingHom.comp
      (GlobalTheory.AdLat.RootNear.incl F)
  have hψ : ∀ t, ψ t ∈ Formalism.L2.Herm.intAf F E := fun t =>
    right_mem F E (GlobalTheory.AdLat.RootNear.incl F t) fun v => (t v).2
  obtain ⟨β, hβ⟩ := exists_glued
    (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] FiniteAdeleRing (𝓞 F) F) (Formalism.L2.Herm.intAf F E)
    (left_mem F E) L N k γ h1 h2 h3 h4 (ψ e) (ψ f) (ψ (a * w)) (hψ _) (hψ _) (hψ _)
    (by rw [← map_mul, hee]) (by rw [← map_natCast ψ, ← map_mul, ← hef, map_sub, map_one])
    (by rw [← map_natCast ψ, ← map_mul, ← map_mul, heu])
  exact ⟨β, fun z => (mem_hat_iff F E L z).trans (hβ _)⟩
end GlobalTheory.LatAdelicBasis
