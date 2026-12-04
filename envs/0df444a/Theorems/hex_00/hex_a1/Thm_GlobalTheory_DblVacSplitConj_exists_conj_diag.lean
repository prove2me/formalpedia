-- Prove2me | Theorems.hex_00.hex_a1.Thm_GlobalTheory_DblVacSplitConj_exists_conj_diag
-- name    : GlobalTheory.DblVacSplitConj.exists_conj_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:19:16.661511+00:00
-- url     : https://prove2.me/theorems/00a159b0-2d89-53c9-b315-bb07a5f177af
-- title:
--   Dbl Vac Split Conj: exists conj diag
-- statement:
--   The Dbl Vac Split Conj construction uses the exists conj diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLatticeDoubleVector.lean#L88-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLatticeDoubleVector.lean#L88-L138

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Definitions.hex_9c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagMemDoubledVacuumLatticeStabilizer
import Definitions.hex_c7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLatticeDoubleVector
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacSplitConj
open GlobalTheory.DblVac Matrix
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

theorem GlobalTheory.DblVacSplitConj.exists_conj_diag : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {d : ℕ} (V : Spc F E d) (v : Pl F) (e : AF F) (θ : AE F E),
    At (evFin F v) e → evFin F v e = 1 → e * e = e → θ * θ = θ → θ * cA σ θ = 0 →
    θ + cA σ θ = algebraMap (AF F) (AE F E) e →
    (∀ z ∈ GlobalTheory.InertSph.latAt V v, θ • z ∈ GlobalTheory.InertSph.latAt V v ∧ cA σ θ • z ∈ GlobalTheory.InertSph.latAt V v) →
    ∃ w₀ ∈ GlobalTheory.DblVac.KD σ V v, ∀ k ∈ GlobalTheory.InertSph.KAt σ V v, ∀ gd : GlobalTheory.DblVac.UD σ V,
      ((gd : GL (Fin d ⊕ Fin d) (AE F E)) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (AE F E)) = Matrix.fromBlocks (mat k) 0 0 1 →
      gd ∈ GlobalTheory.DblVac.KD σ V v →
      w₀ * gd * w₀⁻¹ ∈ GlobalTheory.DblVac.KD σ V v ∧ w₀ * gd * w₀⁻¹ ∈ GlobalTheory.DblVac.PDiag σ V := by sorry
