-- Prove2me | Theorems.hex_3f.hex_a2.Thm_GlobalTheory_SwapShearLines_span_two_planes
-- name    : GlobalTheory.SwapShearLines.span_two_planes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:32:58.876494+00:00
-- url     : https://prove2.me/theorems/3fa22725-d784-5719-a1b9-f34f7c29d1a1
-- title:
--   Swap Shear Lines: span two planes
-- statement:
--   The Swap Shear Lines construction uses the span two planes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReconfiguredTripleCompatibility.lean#L127-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReconfiguredTripleCompatibility.lean#L127-L145

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleCompatibility
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.SwapShearLines
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.SwapShearLines.span_two_planes {d d₁ e : ℕ} (B : Base F E) (H : Plane E d d₁) (H₂ : Plane E d₁ e) (Y : Spc F E d)
    (Y₁ Y₁' : Spc F E d₁) (Y₂ : Spc F E e) (i₀ i₁ j₀ j₁ : ℕ)
    (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) (hH₂ : H₂.IsAdapted σ B Y₁' Y₂ j₀ j₁) (hLL : Y₁'.L = Y₁.L)
    (hL : Y.L.IsLattice E) :
    Submodule.span E ({H.x, H.y, H.ι *ᵥ H₂.x, H.ι *ᵥ H₂.y} ∪ Set.range (fun u => (H.ι * H₂.ι) *ᵥ u)) = ⊤ := by sorry
