-- Prove2me | solution 1 for GlobalTheory.AdelicLattice.exists_inclLat_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:19:25.013491+00:00
-- url     : https://prove2.me/submissions/662b171d-4e9d-4807-b87f-f405b4a6d1e3

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Theorems.hex_bc.hex_a1.Thm_GlobalTheory_AdelicLattice_exists_approx
import Theorems.hex_fc.hex_10.Thm_GlobalTheory_RowLev_Inhab_exists_approx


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
theorem _root_.solution (I : AutInst) {p : ℕ} (hp : p ≠ 0) (y : I.Lf) :
    ∃ (x : I.L) (z : I.Lf), y = inclLat I x + (p : IntAf I.F I.E) • z := by
  obtain ⟨x, hx, z, hz, e⟩ := exists_approx I.L p (Nat.one_le_iff_ne_zero.2 hp) y.1 y.2
  refine ⟨⟨x, hx⟩, ⟨z, hz⟩, Subtype.ext ?_⟩
  rw [e]
  funext i
  show _ + (p : I.E ⊗[I.F] Af I.F) * z i = _ + ((p : IntAf I.F I.E) : I.E ⊗[I.F] Af I.F) * z i
  rw [Subring.coe_natCast]
  rfl
end GlobalTheory.AdelicLattice
