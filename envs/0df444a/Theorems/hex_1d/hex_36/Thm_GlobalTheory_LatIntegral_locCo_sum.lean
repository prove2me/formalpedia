-- Prove2me | Theorems.hex_1d.hex_36.Thm_GlobalTheory_LatIntegral_locCo_sum
-- name    : GlobalTheory.LatIntegral.locCo_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:20.43767+00:00
-- url     : https://prove2.me/theorems/1d368670-bbae-54f8-8b63-e75de8d24c95
-- title:
--   Lat Integral: loc Co sum
-- statement:
--   The Lat Integral construction uses the loc Co sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeAtPlaceIntegralAlmostAll.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeAtPlaceIntegralAlmostAll.lean#L45-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyTwoNotMem
import Definitions.hex_37.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
import Definitions.hex_a5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeAtPlaceIntegralAlmostAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
noncomputable section
open GlobalTheory GlobalTheory.LatIntegral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LatIntegral.locCo_sum {n d : ℕ} {κ : Type} [Fintype κ]
    {B : Matrix (Fin n) (Fin d) (AE F E) → Matrix (Fin n) (Fin d) (AE F E) → AF F} (co : Darboux B κ) (v : Pl F)
    {M : Type} [Fintype M] (a : M → Fv F v) (g : M → Matrix (Fin n) (Fin d) E) (ry rz : M → κ → F)
    (hr : ∀ m, co.e (incM F (g m)) = (fun i => algebraMap F (AF F) (ry m i), fun i => algebraMap F (AF F) (rz m i)))
    (i : κ) :
    (GlobalTheory.LatVac.locCo co v (∑ m, GlobalTheory.EmbChart.atPlace v (a m) • incM F (g m))).1 i =
                 ∑ m, a m * algebraMap F (Fv F v) (ry m i) ∧
      (GlobalTheory.LatVac.locCo co v (∑ m, GlobalTheory.EmbChart.atPlace v (a m) • incM F (g m))).2 i =
        ∑ m, a m * algebraMap F (Fv F v) (rz m i) := by sorry
