-- Prove2me | Theorems.hex_00.hex_71.Thm_GlobalTheory_T_split_lattice_double_vector
-- name    : GlobalTheory.T.split_lattice_double_vector
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:46:41.253473+00:00
-- url     : https://prove2.me/theorems/0071457c-78fa-5c59-a481-e1eb98228022
-- title:
--   T: split lattice double vector
-- statement:
--   The T construction uses the split lattice double vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLatticeDoubleVectorStatement.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLatticeDoubleVectorStatement.lean#L12-L21

import Mathlib
import Definitions.hex_c7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLatticeDoubleVector
import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_ae.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLatticeDoubleVectorStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.split_lattice_double_vector : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {d : ℕ} (V : Spc F E d) (v : Pl F) (e : AF F) (θ : AE F E),
    At (evFin F v) e → evFin F v e = 1 → e * e = e → θ * θ = θ → θ * cA σ θ = 0 →
    θ + cA σ θ = algebraMap (AF F) (AE F E) e →
    (∀ z ∈ GlobalTheory.InertSph.latAt V v, θ • z ∈ GlobalTheory.InertSph.latAt V v ∧ cA σ θ • z ∈ GlobalTheory.InertSph.latAt V v) →
    ∃ w₀ ∈ GlobalTheory.DblVac.KD σ V v, ∀ k ∈ GlobalTheory.InertSph.KAt σ V v, ∀ gd : GlobalTheory.DblVac.UD σ V,
      ((gd : GL (Fin d ⊕ Fin d) (AE F E)) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (AE F E)) = Matrix.fromBlocks (mat k) 0 0 1 →
      gd ∈ GlobalTheory.DblVac.KD σ V v →
      w₀ * gd * w₀⁻¹ ∈ GlobalTheory.DblVac.KD σ V v ∧ w₀ * gd * w₀⁻¹ ∈ GlobalTheory.DblVac.PDiag σ V := by sorry
