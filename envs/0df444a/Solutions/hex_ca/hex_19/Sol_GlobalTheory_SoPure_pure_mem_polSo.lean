-- Prove2me | solution 1 for GlobalTheory.SoPure.pure_mem_polSo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:35:24.559481+00:00
-- url     : https://prove2.me/submissions/c0db686d-8804-4f03-8524-e0e53a4d0347

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Theorems.hex_f5.hex_47.Thm_GlobalTheory_SoPure_pure_mem_of_span
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SoPure
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.SoPure
theorem _root_.solution (B : Base F E) (M : Model σ Y W)
    (hstd : ∀ᶠ w in Filter.cofinite, M.vac w = Set.indicator {x | ∀ i, x i ∈ w.adicCompletionIntegers F} 1)
    (f : SInf F (Fin n × Fin d)) (hf : f ∈ M.Pol B.ψ B.emb)
    (φ : ∀ w : Pl F, (Fin n × Fin d → Fv F w) → ℂ) (hSB : ∀ w, φ w ∈ SB _) (hev : ∀ᶠ w in Filter.cofinite, φ w = M.vac w)
    (hv : φ B.v₁ ∈ Submodule.span ℂ (M.SoLoc B.ψ B.τ₁)) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ ∈ PolData B M ⊓ M.So B.ψ B.τ₁ :=
  Submodule.mem_inf.2 ⟨Submodule.subset_span ⟨f, hf, φ, hSB, hev, rfl⟩, pure_mem_of_span M B.ψ B.τ₁ hstd f (M.So B.ψ B.τ₁)
    (fun φ h1 h2 h3 => by unfold Model.So; exact Submodule.subset_span ⟨f, φ, h1, h2, h3, rfl⟩) φ hSB hev hv⟩
end GlobalTheory.SoPure
