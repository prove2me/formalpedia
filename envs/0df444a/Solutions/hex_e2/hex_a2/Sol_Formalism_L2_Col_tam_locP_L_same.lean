-- Prove2me | solution 1 for Formalism.L2.Col.tam_locP_L_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T05:44:45.758746+00:00
-- url     : https://prove2.me/submissions/2093ca0b-35ef-4528-83b7-a40b681afddc

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_3e.hex_33.Thm_Formalism_L2_Col_tam_locP_L_off
import Theorems.hex_a5.hex_d1.Thm_Formalism_L2_Col_Deco_Ok_mem_locP_L


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {d d₁ : Deco E n ST SG} (hd : d.Ok) (hd₁ : d₁.Ok)
    (h : Deco.SameOff ST SG v d d₁) (Q : HeightOneSpectrum (𝓞 E)) (hQ : ¬ IsOver v Q) :
    localization₂ Q.asIdeal d.L = localization₂ Q.asIdeal d₁.L := by
  by_cases hS : Q ∈ ST
  · ext x
    rw [hd.mem_locP_L ⟨Q, hS⟩, hd₁.mem_locP_L ⟨Q, hS⟩, h.f ⟨Q, hS⟩ hQ]
    show x ∈ localization₂ Q.asIdeal d.N ∧ _ ↔ x ∈ localization₂ Q.asIdeal d₁.N ∧ _
    rw [h.N Q hQ]
  · rw [tam_locP_L_off hd Q hS, tam_locP_L_off hd₁ Q hS, h.N Q hQ]
end Formalism.L2.Col
