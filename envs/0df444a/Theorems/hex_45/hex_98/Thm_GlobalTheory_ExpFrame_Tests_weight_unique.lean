-- Prove2me | Theorems.hex_45.hex_98.Thm_GlobalTheory_ExpFrame_Tests_weight_unique
-- name    : GlobalTheory.ExpFrame.Tests.weight_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:24:30.979323+00:00
-- url     : https://prove2.me/theorems/4598fc7c-d21a-5a41-b99a-14c761562319
-- title:
--   Tests: weight unique
-- statement:
--   The Tests construction uses the weight unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HeightTrivialParameterEqZero.lean#L119-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HeightTrivialParameterEqZero.lean#L119-L152

import Mathlib
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Definitions.hex_c2.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.Published.CharAboveModel
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Tests
variable (l : ℕ) [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]

theorem GlobalTheory.ExpFrame.Tests.weight_unique (hC : GlobalTheory.Published.ChebotarevDegreeOne) {inc : Unit → (E →+* Qbar l)} {W : Wts Unit} {F : Frame l Unit parOne.Nr}
    {Bk : (F.I → Qbar l) → Prop} (h : GalSide Ω inc parOne W F Bk) {mu mu' : Unit → ℕ → ℕ} {θ : F.I → Qbar l}
    (h1 : F.IsEig mu θ) (h2 : F.IsEig mu' θ) : mu () 0 = mu' () 0 := by sorry
