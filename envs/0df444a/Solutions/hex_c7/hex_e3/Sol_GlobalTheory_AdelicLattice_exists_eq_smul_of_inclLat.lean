-- Prove2me | solution 1 for GlobalTheory.AdelicLattice.exists_eq_smul_of_inclLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:15:27.794343+00:00
-- url     : https://prove2.me/submissions/0abab6fa-62dd-4f07-b4e3-6a89783ced7f

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_36.Thm_GlobalTheory_AdelicLattice_incl_mem_iff
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.AdelicLattice
namespace GlobalTheory.AdelicLattice
theorem _root_.solution (I : AutInst) {p : ℕ} (hp : p ≠ 0) (x : I.L) (z : I.Lf)
    (h : inclLat I x = (p : IntAf I.F I.E) • z) : ∃ u : I.L, x = (p : 𝓞 I.E) • u := by
  have hpE : (p : I.E) ≠ 0 := by exact_mod_cast hp
  have hz : (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (((p : I.E)⁻¹ • x.1) i)) = z.1 := by
    funext i
    have hi : Formalism.UG.inclE (F := I.F) (Af I.F) (x.1 i) =
        ((p : IntAf I.F I.E) : I.E ⊗[I.F] Af I.F) * z.1 i := congrFun (congrArg Subtype.val h) i
    rw [Pi.smul_apply, smul_eq_mul, map_mul, hi, Subring.coe_natCast,
      ← map_natCast (Formalism.UG.inclE (F := I.F) (E := I.E) (Af I.F)) p, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hpE, map_one, one_mul]
  refine ⟨⟨_, (incl_mem_iff (F := I.F) I.L I.L_fg I.L_span ((p : I.E)⁻¹ • x.1)).1 (hz ▸ z.2)⟩,
    Subtype.ext (funext fun i => ?_)⟩
  show x.1 i = algebraMap (𝓞 I.E) I.E (p : 𝓞 I.E) * ((p : I.E)⁻¹ * x.1 i)
  rw [map_natCast, mul_inv_cancel_left₀ hpE]
end GlobalTheory.AdelicLattice
