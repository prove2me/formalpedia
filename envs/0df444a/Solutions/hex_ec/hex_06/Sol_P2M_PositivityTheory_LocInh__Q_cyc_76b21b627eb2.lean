-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__Q_cyc_76b21b627eb2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:40:18.366661+00:00
-- url     : https://prove2.me/submissions/04b85ef6-1b72-4fde-8499-155ca9354416

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_10.hex_87.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant_coe__Q_067c58940308
import Theorems.hex_0c.hex_16.Thm_GroundTheory_PAdicHodge_cycloChar_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (g : GQ l) (m : ℕ) (ζ : Om l) (hζ : ζ ^ (l ^ m) = 1) :
    ∃ a : ℕ, ‖(χQ l g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g ζ = ζ ^ a := by
  refine ⟨((cycloChar ⊥ (Per6.toBot g) : ℤ_[l]).toZModPow m).val, ?_,
    cycloChar_spec ⊥ (Per6.toBot g) hζ⟩
  rw [coe_χQ]
  generalize (cycloChar ⊥ (Per6.toBot g) : ℤ_[l]) = z
  have h1 : z - ((z.toZModPow m).val : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ m} := by
    have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      sub_self]
  have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 h1
  rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h2
  exact h2
end PositivityTheory.LocInh
