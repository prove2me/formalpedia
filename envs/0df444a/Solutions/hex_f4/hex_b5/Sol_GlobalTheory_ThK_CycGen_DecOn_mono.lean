-- Prove2me | solution 1 for GlobalTheory.ThK.CycGen.DecOn.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:39:18.205149+00:00
-- url     : https://prove2.me/submissions/ef4274bc-19db-42d6-ae71-da731c72529d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImgSet
import Definitions.hex_15.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataDecomposesAtFinitePlaces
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CycGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.CycGen
namespace DecOn
theorem _root_.solution {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {T T' : Finset (Pl F)}
    {Ψ : (Fin n × Fin d → AF F) → ℂ} {m : ℕ} {f : Fin m → SInf F (Fin n × Fin d)}
    {φ : Fin m → ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ} (hT : T ⊆ T') (h : DecOn B M T Ψ m f φ) :
    DecOn B M T' Ψ m f φ :=
  ⟨fun j => ⟨(h.1 j).1, (h.1 j).2.1, fun v hv => (h.1 j).2.2 v fun hv' => hv (hT hv')⟩, h.2⟩
end DecOn
end GlobalTheory.ThK.CycGen
