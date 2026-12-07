-- Prove2me | solution 1 for GlobalTheory.ConeTateSupp.rho_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:38:46.250182+00:00
-- url     : https://prove2.me/submissions/8fee4bf2-00e5-4cca-9803-f837f3cb0d5c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_af.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedCompare
import Theorems.hex_b0.hex_a4.Thm_GlobalTheory_XTermSupp_schA_fixed_smul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeTateSupp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeTateSupp
theorem _root_.solution {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ)
    (Φ : Fn F n d) (hΦ : Φ ∈ schA F (Fin n × Fin d)) (u : Matrix (Fin n) (Fin d) (AE F E)) :
    ∀ᶠ t in 𝓝 (0 : Af F), M.co.rho ψ (pairA F 0 t • u) Φ = Φ := by
  filter_upwards [GlobalTheory.XTermSupp.schA_fixed_smul ψ hψ Φ hΦ (isCompact_univ (X := Unit)) (fun _ => M.co.e u)
    continuous_const] with t ht
  rw [Darboux.rho, map_smul]
  exact ht () (Set.mem_univ _)
end GlobalTheory.ConeTateSupp
