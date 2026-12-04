-- Prove2me | Theorems.hex_41.hex_06.Thm_GlobalTheory_ProdLevCompactC_exists_compact_entries_bd
-- name    : GlobalTheory.ProdLevCompactC.exists_compact_entries_bd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:43:01.307862+00:00
-- url     : https://prove2.me/theorems/4106edf8-db71-573a-a8e4-89dff2610a2b
-- title:
--   Prod Lev Compact C: exists compact entries bd
-- statement:
--   The Prod Lev Compact C construction uses the exists compact entries bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactEntriesBd.lean#L196-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactEntriesBd.lean#L196-L235

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_9b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactEntriesBd
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory.StdFrames (cpt sg OA mem_OA_iff)
open GlobalTheory.IdemSupport (cP)
open GlobalTheory GlobalTheory.ProdLevCompactC
variable {D : D7}

theorem GlobalTheory.ProdLevCompactC.exists_compact_entries_bd {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (β : GL (Fin n) (E ⊗[F] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F)) (N : ℕ) (hN : N ≠ 0) :
    ∃ C : Set (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E), IsCompact C ∧ ∀ x : GL (Fin n) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E),
      (∀ i j, (N : E ⊗[F] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) *
        (β⁻¹ * Formalism.UG.bc (GlobalTheory.Mass.swapTens F E (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) : _ →+* _) x * β).1 i j ∈
          Formalism.L2.Herm.intAf F E) → ∀ i j, x.1 i j ∈ C := by sorry
