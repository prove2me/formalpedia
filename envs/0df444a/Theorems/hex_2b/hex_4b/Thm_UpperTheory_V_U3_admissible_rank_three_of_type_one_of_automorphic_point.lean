-- Prove2me | Theorems.hex_2b.hex_4b.Thm_UpperTheory_V_U3_admissible_rank_three_of_type_one_of_automorphic_point
-- name    : UpperTheory.V.U3.admissible_rank_three_of_type_one_of_automorphic_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:38:43.09039+00:00
-- url     : https://prove2.me/theorems/2b4b5952-1288-504d-8870-c33ccc2beec2
-- title:
--   U3: admissible rank three of type one of automorphic point
-- statement:
--   The U3 construction uses the admissible rank three of type one of automorphic point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/ExistsFlagCharactersOfUpperTriangular.lean#L163-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/ExistsFlagCharactersOfUpperTriangular.lean#L163-L214

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_71.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsFlagCharactersOfUpperTriangular
import Definitions.hex_5a.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_IsAutI
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AfStmt
import Definitions.hex_e2.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_ExistsFlagCharactersOfUpperTriangular
import Theorems.hex_2f.hex_ce.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockJumpCount_blockJumps_at_mult

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3

theorem UpperTheory.V.U3.admissible_rank_three_of_type_one_of_automorphic_point :
    CohInp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ {r : G ℚ Ω →* GG 3 (PadicAlgCl l)} (h : D.IsPt U g₁ r), ∀ [IsCMField K] (ι : Qbar l ≃+* ℂ),
      TypeI D.η r → D.IsAutIAlt ι r h.mult → _root_.UpperTheory.V.Af.Adm3Alt ι e N (D.rhoK r h.mult) := by sorry
