-- Prove2me | solution 1 for Formalism.IndefR.Eqv.conj_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:15.34605+00:00
-- url     : https://prove2.me/submissions/b5ef4b8c-b09c-49b4-b1b6-fe6a47e424d8

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_ae.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelASt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Matrix
open scoped TensorProduct Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (hF : Formalism.L2.DIV.IsFrame β Λ) (g : GL (Fin V.rank) (Lev.EAf D)) (M : ℕ) (j : Fin V.rank)
    (z : Fin V.rank → Lev.EAf D) (hgz : (g.val - 1) *ᵥ (fun i => β.val i j) = (M : Lev.EAf D) • z) (i : Fin V.rank) :
    ((β⁻¹).val * g.val * β.val) i j =
      (1 : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) i j + (M : Lev.EAf D) * ((β⁻¹).val *ᵥ z) i := by
  have e1 : ((β⁻¹).val * g.val * β.val) i j = ((β⁻¹).val *ᵥ (g.val *ᵥ (fun i => β.val i j))) i := by
    rw [Matrix.mulVec_mulVec]; rfl
  have e2 : g.val *ᵥ (fun i => β.val i j) = (fun i => β.val i j) + (M : Lev.EAf D) • z := by
    rw [← hgz, Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  have e3 : ((β⁻¹).val *ᵥ (fun i => β.val i j)) i = (1 : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) i j := by
    show ((β⁻¹).val * β.val) i j = _
    rw [Units.inv_mul]
  rw [e1, e2, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, e3, smul_eq_mul]
end Formalism.IndefR.Eqv
