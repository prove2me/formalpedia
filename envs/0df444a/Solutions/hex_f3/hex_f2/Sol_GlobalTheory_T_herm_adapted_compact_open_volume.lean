-- Prove2me | solution 1 for GlobalTheory.T.herm_adapted_compact_open_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:01:19.910547+00:00
-- url     : https://prove2.me/submissions/f6749309-49ab-44e3-b02c-f6597bcbb34d

import Mathlib
import Definitions.hex_fd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedCompactOpenVolume
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_d9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedCompactOpenVolumeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_04.hex_f9.Thm_GlobalTheory_ConeBump_disp_proper_near
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n n₁ : ℕ) (X : Spc F E n) (X₁ : Spc F E n₁) (r s : ℕ) (H : Plane E n n₁) (j₀ j₁ : ℕ) (K : Subgroup (UA σ X.J)),
    B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B X X₁ j₀ j₁ → IsCompact (K : Set (UA σ X.J)) →
    ∀ (v : Pl F) (Ω : Set (KAt K (evFin F v) × idelesAt E (evFin F v))), IsOpen Ω →
      (∀ p : KAt K (evFin F v) × idelesAt E (evFin F v), mat p.1.1 *ᵥ incV F H.x = (p.2.1 : AE F E) • incV F H.x → p ∈ Ω) →
      ∃ U ∈ 𝓝 (0 : Fin n → Fv F v ⊗[F] E), ∃ C : Set (idelesAt E (evFin F v)), IsCompact C ∧
        ∀ p : KAt K (evFin F v) × idelesAt E (evFin F v), GlobalTheory.ConeBump.disp v H.x p.1.1 p.2.1 ∈ U → p ∈ Ω ∧ p.2 ∈ C := by
  first | exact @GlobalTheory.ConeBump.disp_proper_near | exact GlobalTheory.ConeBump.disp_proper_near | (intros; apply GlobalTheory.ConeBump.disp_proper_near <;> assumption)
end _root_.GlobalTheory.T
