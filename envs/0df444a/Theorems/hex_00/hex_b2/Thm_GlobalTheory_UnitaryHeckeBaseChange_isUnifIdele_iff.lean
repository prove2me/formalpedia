-- Prove2me | Theorems.hex_00.hex_b2.Thm_GlobalTheory_UnitaryHeckeBaseChange_isUnifIdele_iff
-- name    : GlobalTheory.UnitaryHeckeBaseChange.isUnifIdele_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:16:36.516474+00:00
-- url     : https://prove2.me/theorems/00b2bfe7-4ab6-508e-8927-4b40d318622e
-- title:
--   Unitary Hecke Base Change: is Unif Idele iff
-- statement:
--   The Unitary Hecke Base Change construction uses the is Unif Idele iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ContinuousInfiniteAdeleMap.lean#L540-L557
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ContinuousInfiniteAdeleMap.lean#L540-L557

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (h : IsCMExt F E σ)
include h

theorem GlobalTheory.UnitaryHeckeBaseChange.isUnifIdele_iff (P : HeightOneSpectrum (𝓞 E)) (x : (AE F E)ˣ) : IsUnifIdele σ P x ↔
    ∃ ϖ : (P.adicCompletion E)ˣ, IsUniformiser P ϖ ∧
      (∃ r : 𝓞 E, algebraMap E (P.adicCompletion E) r = ϖ) ∧ toIdele F E x = localIdele P ϖ := by sorry
