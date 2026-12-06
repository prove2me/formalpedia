-- Prove2me | solution 1 for GlobalTheory.ExpFrame.Tests.not_crysWith_cyc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:31.564728+00:00
-- url     : https://prove2.me/submissions/299a30a9-09b9-4676-8c2c-b5dd8422384c

import Mathlib
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Definitions.hex_c2.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
import Theorems.hex_dd.hex_25.Thm_GlobalTheory_ExpFrame_Inhab_crysWith_cyc_pow
import Theorems.hex_6e.hex_d7.Thm_GlobalTheory_ExpFrame_Tests_jumps_unique
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
theorem solution : ¬ CrysWith (rk1 (cyc E Ω l ^ 1)) fun _ => {1} := fun h => by
  have h1 := jumps_unique h (Inhab.crysWith_cyc_pow E Ω l 1)
  have τ : E →ₐ[ℚ] PadicAlgCl l := IsAlgClosed.lift
  have := congrFun h1 τ.toRingHom
  simp at this
