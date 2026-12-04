-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.res_of_Z_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:01.267833+00:00
-- url     : https://prove2.me/submissions/6bcb9394-9607-4df6-abf4-3afabf0f3f56

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeviColsPf
import Definitions.hex_07.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PhaseAtPf
import Theorems.hex_1b.hex_93.Thm_Formalism_L2_SG_NormCut_res_ew_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
namespace Formalism.L2.SG.NormCut
theorem _root_.solution (v : TR.Pl) {c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} (hc : c ∈ IntAf X.B.I.F X.B.I.E) (b : Prop)
    [Decidable b] (hZ : ZMod' X.B.I X.B.g (c - if b then X.ew else 0)) :
    TR.res v ⟨c, hc⟩ = if b then 1 else 0 := by
  set y : ↥(IntAf X.B.I.F X.B.I.E) := if b then ⟨X.ew, X.ew_int⟩ else 0 with hy
  have hyc : ((y : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) = if b then X.ew else 0 := by
    rw [hy]
    split_ifs <;> rfl

  have hker : ∀ w, TR.res w (⟨c, hc⟩ - y) = 0 := by
    rw [TR.res_ker]
    obtain ⟨t, ht, hct⟩ := hZ
    refine ⟨X.ew * t, (IntAf X.B.I.F X.B.I.E).mul_mem X.ew_int ht, ?_⟩
    rw [AddSubgroupClass.coe_sub, hyc]
    show X.ew * (c - (if b then X.ew else 0)) = _
    rw [hct]
    ring
  have h := hker v
  rw [map_sub, sub_eq_zero] at h
  rw [h, hy]
  split_ifs
  · exact res_ew_one TR v
  · exact map_zero _
end Formalism.L2.SG.NormCut
