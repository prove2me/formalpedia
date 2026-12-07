-- Prove2me | Theorems.hex_0a.hex_99.Thm_UpperTheory_TP_K_locUnit_diff
-- name    : UpperTheory.TP.K.locUnit_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:47:11.842973+00:00
-- url     : https://prove2.me/theorems/0a99e163-a37f-5602-9c77-979d12e68f2e
-- title:
--   K: loc Unit diff
-- statement:
--   The K construction uses the loc Unit diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/LocUnit.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/LocUnit.lean#L36-L49

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_ad.hex_b2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLocUnit
import Definitions.hex_8d.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_LocUnit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem UpperTheory.TP.K.locUnit_diff {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E] {σ : E →ₐ[F] E}
    (h2 : Module.finrank F E = 2) {ξ : E} (hξ : ξ ≠ 0) (hσξ : σ ξ = -ξ) (y : E) :
    σ (y - σ y) = -(y - σ y) ∧ ∃ c : F, algebraMap F E c = (y - σ y) * (y - σ y) := by sorry
