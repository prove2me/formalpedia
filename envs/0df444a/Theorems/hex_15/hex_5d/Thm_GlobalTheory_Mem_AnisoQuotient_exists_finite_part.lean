-- Prove2me | Theorems.hex_15.hex_5d.Thm_GlobalTheory_Mem_AnisoQuotient_exists_finite_part
-- name    : GlobalTheory.Mem.AnisoQuotient.exists_finite_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:13:13.551942+00:00
-- url     : https://prove2.me/theorems/155db2dd-7a7f-50aa-8d3b-dc72f67b51b0
-- title:
--   Aniso Quotient: exists finite part
-- statement:
--   The Aniso Quotient construction uses the exists finite part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L340-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L340-L373

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Theorems.hex_ce.hex_a6.Thm_GlobalTheory_VolHeckeCompare_exists_finite_part

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient

theorem GlobalTheory.Mem.AnisoQuotient.exists_finite_part (D : D7) (V : HSp D) : ∃ C : Set (Af D.host.F ⊗[D.host.F] D.host.E), IsCompact C ∧
    ∀ g : GA D V, ∃ γ ∈ GQ V, ∀ B : Matrix (Fin V.rank) (Fin V.rank) D.host.E, (∀ a b, IsIntegral ℤ (B a b)) →
      ∀ a b, finPart D ((mt V (g * γ) * B.map (incA D)) a b) ∈ C := by sorry
