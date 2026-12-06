-- Prove2me | Theorems.hex_2d.hex_b1.Thm_GlobalTheory_DefU_Pairs_eq_bot_or_eq_img
-- name    : GlobalTheory.DefU.Pairs.eq_bot_or_eq_img
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:06.072112+00:00
-- url     : https://prove2.me/theorems/2db18b06-ba5b-5ecd-8d70-7d9ea5b92266
-- title:
--   Pairs: eq bot or eq img
-- statement:
--   The Pairs construction uses the eq bot or eq img property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NontrivialOfNeBot.lean#L75-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NontrivialOfNeBot.lean#L75-L100

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryAdmissibleFiniteMultiplicity
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightRepresentationIrreducible
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
import Definitions.hex_ab.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanUnitaryPointsEquivUnitaryGroupStatement
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_48.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpanRangeEqTopOfIsIrreducible
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.Pairs
variable {H S F P P' : Type} [Group H] [AddCommGroup S] [Module ℂ S] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup P'] [Module ℂ P']
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.DefU.Pairs.eq_bot_or_eq_img [FiniteDimensional ℂ S] {K : Type} {ρ : Representation ℂ H S}
    (hsp : Submodule.span ℂ (Set.range ρ) = ⊤) {R : H → Module.End ℂ F} {j : P →ₗ[ℂ] S →ₗ[ℂ] F}
    (hj : ∀ p x v, j p (ρ x v) = R x (j p v)) {Q : K → Module.End ℂ P}
    {T : K → Module.End ℂ F} (hQ : ∀ k p v, j (Q k p) v = T k (j p v))
    (hP : ∀ N : Submodule ℂ P, (∀ k, ∀ p ∈ N, Q k p ∈ N) → N = ⊥ ∨ N = ⊤) {U : Submodule ℂ F} (hle : U ≤ img j)
    (hU : ∀ x, ∀ u ∈ U, R x u ∈ U) (hT : ∀ k, ∀ u ∈ U, T k u ∈ U) : U = ⊥ ∨ U = img j := by sorry
