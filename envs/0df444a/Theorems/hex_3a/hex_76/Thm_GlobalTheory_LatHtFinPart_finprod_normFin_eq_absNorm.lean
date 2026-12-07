-- Prove2me | Theorems.hex_3a.hex_76.Thm_GlobalTheory_LatHtFinPart_finprod_normFin_eq_absNorm
-- name    : GlobalTheory.LatHtFinPart.finprod_normFin_eq_absNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:26:36.462164+00:00
-- url     : https://prove2.me/theorems/3a761eef-7e75-5e15-9c19-e8a01f467e19
-- title:
--   Lat Ht Fin Part: finprod norm Fin eq abs Norm
-- statement:
--   The Lat Ht Fin Part construction uses the finprod norm Fin eq abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeVectorContentIdealNormProduct.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeVectorContentIdealNormProduct.lean#L25-L43

import Mathlib
import Definitions.hex_01.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealExistsStatement
import Definitions.hex_39.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentIdealLocalValuationBoundStatement
import Definitions.hex_02.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentIdealLocalLatticeValuationStatement
import Definitions.hex_5b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOfValuationProfileStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormProductOverPlacesStatement
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealNormProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatHtFinPart

theorem GlobalTheory.LatHtFinPart.finprod_normFin_eq_absNorm : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), Submodule.IsLattice E L → ∀ u : Fin n → E, u ≠ 0 →
      ∃ I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E, I ≠ 0 ∧ (∀ c : E, c ∈ I ↔ c • u ∈ L) ∧
        ∏ᶠ v, (GlobalTheory.EisMidHt.normFin F L v (fun i => compFin F E v (GlobalTheory.EisMidHt.adVec F u i)) : ℝ) =
          (FractionalIdeal.absNorm I : ℝ) := by sorry
