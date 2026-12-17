-- Prove2me | solution 1 for GlobalTheory.T.compact_open_places_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:00:57.747325+00:00
-- url     : https://prove2.me/submissions/37c9c5f6-9e7f-419a-a634-8ae384a58a92

import Mathlib
import Definitions.hex_66.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenPlacesStable
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenPlacesStableStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_a2.hex_11.Thm_GlobalTheory_TruncFix_fix_off_bad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∃ S₀ : Finset (Pl F), ∀ (S T : Finset (Pl F)) (k : UA σ G.W.J), S₀ ⊆ S → T ⊆ S →
      (∀ u : AF F, At (evI F) u → u • (mat k - 1) = 0) →
      (∀ w ∈ S, ∀ u : AF F, At (evFin F w) u → u • (mat k - 1) = 0) →
      (∀ w, w ∉ S → ∀ γ, (γ * Matrix.transpose (mat k) ∈ latAtV G.V G.W w ↔ γ ∈ latAtV G.V G.W w)) →
      (∀ w, w ∉ S → ∀ γ, (γ * Matrix.transpose (mat k) ∈ latAtV G.V' G.W w ↔ γ ∈ latAtV G.V' G.W w)) →
      (∀ (f : SInf F (Fin a × Fin (a + a'))) (φ : ∀ w : Pl F, (Fin a × Fin (a + a') → Fv F w) → ℂ),
        (∀ w, φ w ∈ SB (Fin a × Fin (a + a') → Fv F w)) → (∀ w ∉ T, φ w = G.M.vac w) →
        om (1, k) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) ∧
      (∀ (f : SInf F (Fin a' × Fin (a + a'))) (φ : ∀ w : Pl F, (Fin a' × Fin (a + a') → Fv F w) → ℂ),
        (∀ w, φ w ∈ SB (Fin a' × Fin (a + a') → Fv F w)) → (∀ w ∉ T, φ w = G.M'.vac w) →
        om' (1, k) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) := by
  first | exact @GlobalTheory.TruncFix.fix_off_bad | exact GlobalTheory.TruncFix.fix_off_bad | (intros; apply GlobalTheory.TruncFix.fix_off_bad <;> assumption)
end _root_.GlobalTheory.T
