-- Prove2me | Theorems.hex_28.hex_54.Thm_GlobalTheory_ArchSch_OrthPlane_inner_right
-- name    : GlobalTheory.ArchSch.OrthPlane.inner_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:21:07.725968+00:00
-- url     : https://prove2.me/theorems/285423ca-97f0-5b41-8004-6d665cc8edda
-- title:
--   Orth Plane: inner right
-- statement:
--   The Orth Plane construction uses the inner right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumThreeComm.lean#L69-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumThreeComm.lean#L69-L88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_ed.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumThreeComm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.ArchSch GlobalTheory.ArchSch.OrthPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ArchSch.OrthPlane.inner_right {σ : E →ₐ[F] E} {n d d₁ : ℕ} (J : Matrix (Fin d) (Fin d) E) (ι : Matrix (Fin d) (Fin d₁) E)
    (x₀ : Fin d → E) (h : ∀ m, ∑ j, ∑ l, x₀ j * J j l * σ (ι l m) = 0) (a : Fin n → AE F E)
    (z : Matrix (Fin n) (Fin d₁) (AE F E)) (i k : Fin n) :
    ∑ j, ∑ l, Matrix.vecMulVec a (incV F x₀) i j * incM F J j l *
      cA σ ((incM F (1 : Matrix (Fin n) (Fin n) E) * z * (incM F ι)ᵀ) k l) = 0 := by sorry
