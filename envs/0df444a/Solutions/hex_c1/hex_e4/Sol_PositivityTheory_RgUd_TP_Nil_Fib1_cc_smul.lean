-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib1.cc_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:09:59.979845+00:00
-- url     : https://prove2.me/submissions/52faddc0-81c0-4a1b-8335-0868b504c767

import Definitions.hex_08.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_Zpart
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
import Definitions.hex_33.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ZpartUnique
import Theorems.hex_83.hex_db.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_zpart_spec
import Theorems.hex_75.hex_6e.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_zpart_unique
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Fib1
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} (hZ : CR Z) (t : k) {x : Matrix (Fin n) (Fin n) k}
    (hx : x ∈ CC Z) : t • x ∈ CC Z ∧ zpart Z (t • x) = t • zpart Z x := by
  obtain ⟨h0, hn0⟩ := zpart_spec hx
  have hB : t • x ∈ Bz Z := fun a ha => by rw [mul_smul_comm, smul_mul_assoc, hx.2 a ha]
  have hn : IsNilpotent (t • x - t • zpart Z x) := by
    rw [← smul_sub]
    obtain ⟨m, hm⟩ := hn0
    exact ⟨m, by rw [smul_pow, hm, smul_zero]⟩
  have hc : t • zpart Z x ∈ Z := Z.smul_mem h0 t
  exact ⟨⟨⟨_, hc, hn⟩, hB⟩, zpart_unique hZ hB hc hn⟩
end PositivityTheory.RgUd.TP.Nil.Fib1
