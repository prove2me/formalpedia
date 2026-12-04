-- Prove2me | Theorems.hex_2a.hex_8e.Thm_GlobalTheory_St_G_LevelConj_cmp_span
-- name    : GlobalTheory.St.G.LevelConj.cmp_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:20:50.353927+00:00
-- url     : https://prove2.me/theorems/2a8ebefa-017a-5406-aef4-3f60746b1e76
-- title:
--   Level Conj: cmp span
-- statement:
--   The Level Conj construction uses the cmp span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalUnitaryLatticesOfLevel.lean#L129-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalUnitaryLatticesOfLevel.lean#L129-L152

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterizationStatement
import Definitions.hex_07.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGLConjLatticePairsCovByDvrStatement
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLevelLocalDualQuotientLengthOneStatement
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_53.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryLatticesOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.LevelConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  {v : HeightOneSpectrum (𝓞 F)}
variable {π : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F}

theorem GlobalTheory.St.G.LevelConj.cmp_span {L : Submodule (𝓞 E) (Fin n → E)} (hL : IsLat L) :
    Submodule.span (v.adicCompletion F) (cmp π L : Set (Fin n → v.adicCompletion F)) = ⊤ := by sorry
