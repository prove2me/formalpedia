-- Prove2me | Theorems.hex_06.hex_57.Thm_GlobalTheory_Mem_AnisoQuotient_exists_basis
-- name    : GlobalTheory.Mem.AnisoQuotient.exists_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:13:08.414367+00:00
-- url     : https://prove2.me/theorems/0657f2ee-2e28-5d55-b482-19890f308801
-- title:
--   Aniso Quotient: exists basis
-- statement:
--   The Aniso Quotient construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L93-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L93-L115

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_55.hex_01.Thm_GlobalTheory_FockBasisMatrix_exists_basis
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_QuadNormBase_exists_basis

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
variable {E I : Type} [Field E] [NumberField E] [Fintype I] {τ : I → (E →+* ℂ)}

theorem GlobalTheory.Mem.AnisoQuotient.exists_basis [IsTotallyComplex E] (hτ : Function.Bijective fun i => InfinitePlace.mk (τ i)) :
    ∃ b : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) ℝ (I → ℂ),
      ∀ k, b k = Pi.ringHom τ (integralBasis E k) := by sorry
