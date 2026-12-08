-- Prove2me | solution 1 for GlobalTheory.DefDoubling.mem_of_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:58:45.144224+00:00
-- url     : https://prove2.me/submissions/110681c2-5fe2-4ea3-852c-1b7235cba7f3

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_7d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemLatHatOfFinOne
import Theorems.hex_9b.hex_f6.Thm_GlobalTheory_DefDoubling_commute_theta_of_definite
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cont
open GlobalTheory GlobalTheory.DefDoubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.DefDoubling
theorem _root_.solution {σ : E →ₐ[F] E} {B : Base F E} {n : ℕ} {X : Spc F E n}
    (hX : X.IsHerm σ B n 0 ∨ X.IsHerm σ B 0 n) {K : Subgroup (UA σ X.J)} (hK : IsStab B K) (g : UA σ X.J)
    (h1 : ∀ z ∈ latHat X, mat g *ᵥ z ∈ latHat X) (h2 : ∀ z ∈ latHat X, mat g⁻¹ *ᵥ z ∈ latHat X) : g ∈ K :=
  (hK g).2 ⟨fun w => commute_theta_of_definite hX w _, fun z hz => ⟨h1 z hz, h2 z hz⟩⟩
end GlobalTheory.DefDoubling
