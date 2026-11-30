-- Prove2me | Theorems.hex_3a.hex_10.Thm_GlobalTheory_Mem_ClassFinite_exists_compact_of_entries
-- name    : GlobalTheory.Mem.ClassFinite.exists_compact_of_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:44:41.747056+00:00
-- url     : https://prove2.me/theorems/3a10e654-215e-566b-ac97-ea3db9947fd6
-- title:
--   Class Finite: exists compact of entries
-- statement:
--   The Class Finite construction uses the exists compact of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteClassSetHermitianUnitaryOpenLevel.lean#L54-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteClassSetHermitianUnitaryOpenLevel.lean#L54-L87

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_74.hex_48.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsFiniteUnitaryClassesOfDualEqSmul_87ddafdad67ddc06
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory.AdLat
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ClassFinite

theorem GlobalTheory.Mem.ClassFinite.exists_compact_of_entries {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (hJ : J.det ≠ 0)
    (C : Set (R ⊗[F] E)) (hC : IsCompact C) :
    ∃ K : Set (HA R σ J), IsCompact K ∧ ∀ h : HA R σ J, (∀ i j, (HA.mat R σ J h).1 i j ∈ C) → h ∈ K := by sorry
