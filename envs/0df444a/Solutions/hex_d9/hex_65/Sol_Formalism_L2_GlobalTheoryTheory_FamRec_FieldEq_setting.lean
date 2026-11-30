-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq.setting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:05:52.95707+00:00
-- url     : https://prove2.me/submissions/656940c5-7696-4824-b773-f90d305d936b

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_27.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_ff
import Theorems.hex_81.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fd
import Theorems.hex_e9.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fmuN
import Theorems.hex_66.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fmuMaxN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
open Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)] [∀ u0, Nonempty (W u0)] {Top Top' : Type}
  [Fintype Top] [Fintype Top'] {m f f' : ℕ} {A : Data U0 W Top m f} {B : Data U0 W Top' m f'} {eT : Top ≃ Top'}
  {eF : Fin f ≃ Fin f'}
variable (h : FieldEq A B eT eF)
include h
namespace Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
theorem _root_.solution (C : Consts) (hA : A.HidaSetting C) : B.HidaSetting C := by
  obtain rfl := h.ff
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := hA
  rw [h.x] at a1
  rw [h.b] at a2
  rw [h.a] at a3
  rw [h.b'] at a4
  rw [h.k] at a5
  rw [h.v] at a6
  rw [h.fd] at a10
  rw [h.fT] at a11
  rw [h.fmuN, h.fmuMaxN] at a12
  rw [h.delBar] at a14
  rw [h.etaBar] at a15
  rw [h.eBar] at a16 a17
  refine ⟨a1, a2, a3, a4, a5, a6, a7, fun t => ?_, fun u0 j ρ => ?_, a10, a11, a12, a13, a14, a15, a16, a17⟩
  · have := a8 (eT.symm t); rwa [h.aT, Equiv.apply_symm_apply] at this
  · have := a9 u0 j (eF.symm ρ); rwa [h.w, Equiv.apply_symm_apply] at this
end Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
