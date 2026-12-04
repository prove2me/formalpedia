-- Prove2me | Theorems.hex_0a.hex_32.Thm_PositivityTheory_Rg_Rs_SatakeVectors_isSatVecGL_of_ind
-- name    : PositivityTheory.Rg.Rs.SatakeVectors.isSatVecGL_of_ind
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:08:47.077465+00:00
-- url     : https://prove2.me/theorems/0a32f3e9-6240-5a9b-8f85-faced32dc086
-- title:
--   Satake Vectors: is Sat Vec GL of ind
-- statement:
--   The Satake Vectors construction uses the is Sat Vec GL of ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSatCore.lean#L42-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSatCore.lean#L42-L131

import Definitions.hex_c4.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatDefs
import Definitions.hex_8d.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreB
import Definitions.hex_b5.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreC
import Definitions.hex_02.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreD
import Definitions.hex_dd.hex_59.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDiscreteUOfIsDiscrete
import Definitions.hex_3d.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCore
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SatakeVectors
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
open PositivityTheory.Rg.Rs.SatakeVectors.Core

theorem PositivityTheory.Rg.Rs.SatakeVectors.isSatVecGL_of_ind {c N : ℕ} {n : Fin c → ℕ} (h : ∑ i, n i = N) {w : HeightOneSpectrum (𝓞 E)}
    (U : ∀ i, Submodule ℂ (Sm E (n i)))
    (hst : ∀ i (g : GL (Fin (n i)) (Af E)), ∀ ψ ∈ U i, finRep E (n i) g ψ ∈ U i)
    (hsm : ∀ i, ∀ ψ ∈ U i, IsOpen {g : GL (Fin (n i)) (w.adicCompletion E) | finRep E (n i) (locGL E (n i) w g) ψ = ψ})
    (S : Fin c → Multiset ℂˣ) (hS : ∀ i, SatLike (U i) w (S i))
    {F : Sm E N} (h0 : F ≠ 0) (hK : ∀ k ∈ GlobalTheory.LFun.KGL w N, finRep E N (locGL E N w k) F = F)
    (hu : ∀ u ∈ unipRad (Ad E) (stdBlocks n h), ∀ g, F.1 (u * g) = F.1 g)
    (ht : ∀ (k : Kinf E N) (g : GL (Fin N) (Af E)),
      (fun m => F.1 (leviEmb (Ad E) (stdBlocks n h) m * (infGL E N (Unitary.toUnits k) * finGL E N g))) ∈
        GlobalTheory.BCWords.tensorSp U) :
    GlobalTheory.LFun.IsSatVecGL w ((finRep E N).comp (locGL E N w)) F
      (∑ i, (S i).map (· * qU w ((modExp (fun i => Fin (n i)) i : ℂ) / 2))) := by sorry
