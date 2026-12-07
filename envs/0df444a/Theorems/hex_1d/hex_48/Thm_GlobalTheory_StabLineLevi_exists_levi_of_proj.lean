-- Prove2me | Theorems.hex_1d.hex_48.Thm_GlobalTheory_StabLineLevi_exists_levi_of_proj
-- name    : GlobalTheory.StabLineLevi.exists_levi_of_proj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:46:00.625238+00:00
-- url     : https://prove2.me/theorems/1d4871d3-f5bd-5fe3-ba3f-0187c1bcc3ff
-- title:
--   Stab Line Levi: exists levi of proj
-- statement:
--   The Stab Line Levi construction uses the exists levi of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L179-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L179-L197

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.StabLineLevi.exists_levi_of_proj {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} (H' : Plane E d d₁)
    (πa : Matrix (Fin d₁) (Fin d) (AE F E)) (q1 : πa * incM F H'.ι = 1)
    (q2 : incM F W.J * (incM F H'.ι).map (cA σ).toRingHom = πaᵀ * incM F W₁.J)
    (q3 : (incM F H'.ι)ᵀ * incM F W.J = incM F W₁.J * πa.map (cA σ).toRingHom)
    (p4 : πa *ᵥ incV F H'.x = 0) (p5 : πa *ᵥ incV F H'.y = 0) (h₁ : UA σ W₁.J) :
    ∃ m : UA σ W.J, IsLevi H' 1 h₁ m := by sorry
