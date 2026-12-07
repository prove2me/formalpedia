-- Prove2me | Theorems.hex_33.hex_48.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_exists_at__k_2264d26fb407
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_exists_at__k_2264d26fb407
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:09:27.314508+00:00
-- url     : https://prove2.me/theorems/33485344-dd7d-5da1-857a-a013f4d4b3de
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK exists at  k 2264d26fb407: P2 M Positivity Theory Siegel Weil Formula KK exists at  k 2264d26fb407
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK exists at  k 2264d26fb407 construction uses the P2 M Positivity Theory Siegel Weil Formula KK exists at  k 2264d26fb407 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKkfinTDer.lean#L217-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKkfinTDer.lean#L217-L222

import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_de.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKkfinTDer
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ)
variable {d}

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_exists_at__k_2264d26fb407 (ξ : d.κ → mixedEmbedding.mixedSpace F) :
    ∃ v : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E), At (evI F) v ∧ d.dd.e v = (Dense.pt ξ 0, 0) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«exists_at'_k» := P2M_PositivityTheory_SiegelWeilFormula_KK_exists_at__k_2264d26fb407
