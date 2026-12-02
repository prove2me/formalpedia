-- Prove2me | Theorems.hex_25.hex_92.Thm_GlobalTheory_HeightsClauseCompare_partB_iff
-- name    : GlobalTheory.HeightsClauseCompare.partB_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:41:14.100674+00:00
-- url     : https://prove2.me/theorems/2592cd24-fab5-55b1-a0f2-c51b0dc777e4
-- title:
--   Heights Clause Compare: part B iff
-- statement:
--   The Heights Clause Compare construction uses the part B iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapLocRing.lean#L241-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapLocRing.lean#L241-L274

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_a8.hex_fd.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LocalRingStructure
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LetterSandwichOfFrobMatrices
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CriterionWithoutRoot
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapLocRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_WachLettersCompare_Q_pow_smul_cancel
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_WachLettersCompare_letE_mul_self
import Theorems.hex_36.hex_07.Thm_GlobalTheory_WachLettersCompare_letE_smul_mem
import Theorems.hex_04.hex_52.Thm_GlobalTheory_WachLettersCompare_mem_Nl_iff
import Theorems.hex_07.hex_72.Thm_GlobalTheory_WachLettersCompare_neZero_letters
import Theorems.hex_ba.hex_3e.Thm_P2M_GlobalTheory_WachLettersCompare__D_smulA_1d6e3a28cb08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightsClauseCompare
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.LocalRingStructure
open GlobalTheory.WachLettersCompare (mem_Nl_iff letE_smul_mem φD_smulA neZero_letters Q_pow_smul_cancel
  letE_mul_self)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem GlobalTheory.HeightsClauseCompare.partB_iff {ι : Type} [Fintype ι] (nb : Module.Basis ι (LetA O n) ↥(W.N T))
    (hO : ∀ ζ : LL, IsPrimitiveRoot ζ (PD.p ^ W.s) → ∃ c : O, algebraMap O LL c = ζ) :
    PartB W T ↔ ∀ x : W.DD T, (∃ k : ℕ, W.Q ^ k • x ∈ W.N T) →
      (x ∈ W.N T ↔ ∀ i ζ, QRoot W i ζ → ∀ k : ℕ, W.Q ^ k • x ∈ W.N T →
        W.Q ^ k • x ∈ vanI W i ζ k • W.N T) := by sorry
