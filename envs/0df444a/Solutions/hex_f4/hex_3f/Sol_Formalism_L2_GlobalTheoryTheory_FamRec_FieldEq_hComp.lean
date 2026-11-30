-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq.hComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:45:16.478963+00:00
-- url     : https://prove2.me/submissions/9cc0ee0d-d99b-405f-b92b-776897f6bc31

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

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
theorem _root_.solution (C : Consts) (hA : A.HComp C) : B.HComp C := by
  intro u0 u u'
  have h1 := hA u0 u u'
  have e := h.sumT (fun y => y * Real.log (B.T u0 u))
  have e' := h.sumT (fun y => y * Real.log (B.T u0 u'))
  rw [h.fh, h.fT, h.nT, h.a, h.La, h.B0, e, e'] at h1
  exact h1
end Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
