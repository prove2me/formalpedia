-- Prove2me | solution 1 for GlobalTheory.GridJoin.SameSp.perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:34:00.107503+00:00
-- url     : https://prove2.me/submissions/1f5646ae-b7fe-4abb-9c7b-c0201ae8b460

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.GridJoin
namespace SameSp
theorem _root_.solution {V V' : HSp D} (h : SameSp V V') {b : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
    {b' : D.what₂.Tau → Matrix (Fin V'.rank) (Fin V'.rank) ℂ} (e : HEq b' b) (σ' : D.what₂.Tau → Equiv.Perm (Fin V'.rank)) :
    ∃ σ : D.what₂.Tau → Equiv.Perm (Fin V.rank),
      HEq (fun τ => (b' τ).submatrix id (σ' τ)) (fun τ => (b τ).submatrix id (σ τ)) := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  obtain rfl := eq_of_heq e
  exact ⟨σ', HEq.rfl⟩
end SameSp
end GlobalTheory.GridJoin
