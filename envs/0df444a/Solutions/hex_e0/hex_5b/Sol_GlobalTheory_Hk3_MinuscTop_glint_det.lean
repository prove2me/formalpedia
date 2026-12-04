-- Prove2me | solution 1 for GlobalTheory.Hk3.MinuscTop.glint_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:46:53.975488+00:00
-- url     : https://prove2.me/submissions/066f5606-755f-418b-b78c-210f5519771a

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTerm
import Theorems.hex_e0.hex_2b.Thm_GlobalTheory_Hk3_MinuscTop_det_int
import Theorems.hex_6c.hex_2e.Thm_GlobalTheory_Hk3_MinuscTop_glint_entry
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.MinuscTop
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
local notation "Γ" => WithZero (Multiplicative ℤ)
namespace GlobalTheory.Hk3.MinuscTop
theorem _root_.solution {g : GL (Fin n) L} (hg : g ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L)) :
    Valued.v (g : Matrix (Fin n) (Fin n) L).det = 1 := by
  have h1 := det_int _ (glint_entry hg)
  have h2 := det_int _ (glint_entry (inv_mem hg))
  have h3 : (g : Matrix (Fin n) (Fin n) L).det * ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have h4 := congrArg Valued.v h3
  rw [map_mul, map_one] at h4
  refine le_antisymm h1 ?_
  calc (1 : Γ) = _ := h4.symm
    _ ≤ Valued.v (g : Matrix (Fin n) (Fin n) L).det * 1 := mul_le_mul' le_rfl h2
    _ = _ := mul_one _
end GlobalTheory.Hk3.MinuscTop
