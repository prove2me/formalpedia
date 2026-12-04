-- Prove2me | Theorems.hex_32.hex_0b.Thm_GlobalTheory_UnifConj_val_of_cong
-- name    : GlobalTheory.UnifConj.val_of_cong
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:44:18.347608+00:00
-- url     : https://prove2.me/theorems/320bb735-b00e-53df-80d6-543bd3a12026
-- title:
--   Unif Conj: val of cong
-- statement:
--   The Unif Conj construction uses the val of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLocalIdele.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLocalIdele.lean#L17-L33

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Ker
open TensorProduct Formalism.UG Formalism.UG.P
noncomputable section
open GlobalTheory GlobalTheory.UnifConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnifConj.val_of_cong (P : HeightOneSpectrum (𝓞 E)) (x : P.adicCompletion E) (b : 𝓞 E) (hb : b ∈ P.asIdeal)
    (hb2 : b ∉ P.asIdeal ^ 2) (h : Valued.v (x - algebraMap E _ (b : E)) ≤ WithZero.exp (-((2 : ℕ) : ℤ))) :
    Valued.v x = WithZero.exp (-1 : ℤ) := by sorry
