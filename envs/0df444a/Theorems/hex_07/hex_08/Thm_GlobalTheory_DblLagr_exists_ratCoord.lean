-- Prove2me | Theorems.hex_07.hex_08.Thm_GlobalTheory_DblLagr_exists_ratCoord
-- name    : GlobalTheory.DblLagr.exists_ratCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:55:15.074677+00:00
-- url     : https://prove2.me/theorems/0708759f-42c9-560f-ba4d-50ec1952b564
-- title:
--   Dbl Lagr: exists rat Coord
-- statement:
--   The Dbl Lagr construction uses the exists rat Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedW.lean#L23-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedW.lean#L23-L57

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
import Definitions.hex_48.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelic
import Definitions.hex_b8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlane
import Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpace
import Definitions.hex_03.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsToAdaptedW
import Theorems.hex_f4.hex_c9.Thm_GlobalTheory_MixedLagrGram_hTens_eq_trace
import Theorems.hex_80.hex_27.Thm_GlobalTheory_MixedLagrGram_incM_map_cA
import Theorems.hex_95.hex_e2.Thm_GlobalTheory_MixedLagr_hTens_vecMulVec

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
noncomputable section
open GlobalTheory GlobalTheory.DblLagr
open GlobalTheory.MixedLagr (hat hat_add hat_smul hTens_vecMulVec)
open GlobalTheory.MixedLagrGram (hTens_eq_trace incM_map_cA)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblLagr.exists_ratCoord {α β κ : Type} (e : Matrix α β (AE F E) ≃ₗ[AF F] (κ → AF F) × (κ → AF F))
    (h : ∀ x : Matrix α β E, ∃ w : (κ → F) × (κ → F), e (incM F x) = hat w) :
    ∃ f : Matrix α β E →ₗ[F] (κ → F) × (κ → F), Function.Injective f ∧ ∀ x, hat (f x) = e (incM F x) := by sorry
