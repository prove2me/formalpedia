-- Prove2me | Theorems.hex_03.hex_ee.Thm_GlobalTheory_HalfAdjLattice_mulVec_mem_hatL
-- name    : GlobalTheory.HalfAdjLattice.mulVec_mem_hatL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:56:59.82425+00:00
-- url     : https://prove2.me/theorems/03ee578f-52c7-5df0-8ab2-45bc94f6dee5
-- title:
--   Half Adj Lattice: mul Vec mem hat L
-- statement:
--   The Half Adj Lattice construction uses the mul Vec mem hat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentSumSelfDualFramesBound.lean#L300-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentSumSelfDualFramesBound.lean#L300-L313

import Mathlib
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.HalfAdjLattice
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas.Lat
variable {D : D7}

theorem GlobalTheory.HalfAdjLattice.mulVec_mem_hatL {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin m → D.host.E)}
    {Λ' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {β : GL (Fin m) (EAf D)} {β' : GL (Fin n) (EAf D)}
    (hβ : Formalism.L2.DIV.IsFrame β Λ) (hβ' : Formalism.L2.DIV.IsFrame β' Λ') {A : Matrix (Fin m) (Fin n) (EAf D)}
    (hA : IsIntM ((β⁻¹).val * A * β'.val)) {v : Fin n → EAf D} (hv : v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ') :
    A *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ := by sorry
