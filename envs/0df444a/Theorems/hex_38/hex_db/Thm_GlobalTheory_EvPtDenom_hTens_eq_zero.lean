-- Prove2me | Theorems.hex_38.hex_db.Thm_GlobalTheory_EvPtDenom_hTens_eq_zero
-- name    : GlobalTheory.EvPtDenom.hTens_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:35:57.958334+00:00
-- url     : https://prove2.me/theorems/38db6934-2d29-5ed3-8696-b1e3083c4e2b
-- title:
--   Ev Pt Denom: h Tens eq zero
-- statement:
--   The Ev Pt Denom construction uses the h Tens eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlanePairRestriction.lean#L121-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlanePairRestriction.lean#L121-L151

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalSupportCommonDenominator
import Definitions.hex_c3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleMovedHeisenbergLatticePolynomialHeigh
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_25.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorStandardCharTrivial
import Definitions.hex_dc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTenth
import Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlanePairRestriction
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.EvPtDenom

theorem GlobalTheory.EvPtDenom.hTens_eq_zero {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n n₁ d : ℕ} (JX : Matrix (Fin n) (Fin n) E) (JW : Matrix (Fin d) (Fin d) (AE F E)) (ι : Matrix (Fin n) (Fin n₁) E)
    (y : Fin n → E) (hy : ∀ u, form σ JX (ι *ᵥ u) y = 0) (z : Matrix (Fin n₁) (Fin d) (AE F E)) (w : Fin d → AE F E) :
    hTens (cA σ) (incM F JX) JW (incM F ι * z) (Matrix.vecMulVec (incV F y) w) = 0 := by sorry
