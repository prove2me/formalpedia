-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.Asm.conj_mem_Bz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:18:45.721233+00:00
-- url     : https://prove2.me/submissions/359c6229-a0e3-423d-8ffd-c1478d3a13d3

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_6e.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestSide
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
import Theorems.hex_91.hex_79.Thm_PositivityTheory_RgUd_T_Desc_Asm_comm_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.Asm
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {g : GL (Fin n) k} (hg : g ∈ Gz Z)
    {x} (hx : x ∈ Bz Z) : g.val * x * g⁻¹.val ∈ Bz Z := by
  intro a ha
  calc a * (g.val * x * g⁻¹.val) = (a * g.val) * x * g⁻¹.val := by noncomm_ring
    _ = g.val * (a * x) * g⁻¹.val := by rw [hg a ha]; noncomm_ring
    _ = g.val * x * (a * g⁻¹.val) := by rw [hx a ha]; noncomm_ring
    _ = g.val * x * g⁻¹.val * a := by rw [comm_inv hg ha]; noncomm_ring
end PositivityTheory.RgUd.T.Desc.Asm
