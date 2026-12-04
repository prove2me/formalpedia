-- Prove2me | Theorems.hex_37.hex_29.Thm_UpperTheory_finiteLevel_cyclotomic_of_openEmbedding
-- name    : UpperTheory.finiteLevel_cyclotomic_of_openEmbedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:11.89294+00:00
-- url     : https://prove2.me/theorems/372964cb-1ca6-5f7c-9429-08f33880e3b2
-- title:
--   Upper Theory: finite Level cyclotomic of open Embedding
-- statement:
--   The Upper Theory construction uses the finite Level cyclotomic of open Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FiniteLevelCyclotomicOfOpenEmbedding.lean#L159-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FiniteLevelCyclotomicOfOpenEmbedding.lean#L159-L228

import Definitions.hex_7d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateDefs
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_a6.hex_42.Def_ReciprocityTheory_GroupCohomology_ImportsAlt
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContCohomologyTransportMulEquiv
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_54.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteLevelCyclotomicOfOpenEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology

theorem UpperTheory.finiteLevel_cyclotomic_of_openEmbedding :
    LocalPublishedTheorems → ∀ {v l : ℕ} [Fact v.Prime] [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ v), IsOpenEmbedding φ → FinLevelMod l G ((cyc v l).comp φ) (if v = l then φ.range.index else 0) := by sorry
