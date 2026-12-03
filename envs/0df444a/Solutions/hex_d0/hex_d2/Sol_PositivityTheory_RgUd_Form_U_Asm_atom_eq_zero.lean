-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.atom_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T04:04:55.361048+00:00
-- url     : https://prove2.me/submissions/9f8fed8c-13ef-4422-b1c5-0a12eafc0fbe

import Definitions.hex_ae.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_IsLatticeStandardLattice
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_AtomEqZero
import Theorems.hex_2f.hex_bc.Thm_PositivityTheory_RgUd_Form_U_Asm_atom_spec
import Theorems.hex_72.hex_69.Thm_PositivityTheory_RgUd_Form_U_Asm_atom_prop
import Theorems.hex_32.hex_4c.Thm_PositivityTheory_RgUd_Form_U_Asm_chain_lvl
import Theorems.hex_db.hex_67.Thm_PositivityTheory_RgUd_Form_U_Asm_chain_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (hUD : UDens k) (hUA : UAtom k) {ψ : AddChar k Circle} (hψc : Continuous ψ) (hψ1 : ψ ≠ 1) {N : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth π)
  (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution (hUS : USplit k) (hUL : ULift k) (hTB : ThmB k) (hirr : π.IsIrreducible) (hB : IsInvForm π B)
    (d : ℕ) (hd : d + 2 ≤ N) (hne : ∃ v, chain hUD hψc hψ1 π hs B (d + 1) v v ≠ 0) :
    ∀ v w, atom hUD hUA hψc hψ1 π hs B d v w = 0 := by
  have hL := chain_lvl hUD hψc hψ1 π hs B hB d hd
  obtain ⟨hAt, -⟩ := atom_spec hUD hUA hψc hψ1 π hs B d hd hL
  obtain ⟨hD, -⟩ := chain_succ hUD hψc hψ1 π hs B d hd hL
  obtain ⟨c, hc⟩ := atom_prop hUD hUA hψc hψ1 π hs B hUL hTB hirr hB d hd
  have h0 := (hUS ψ hψc hψ1 (N - 2 - d) N (by omega) V π hs (d : ℝ) (chain hUD hψc hψ1 π hs B d)
    (atom hUD hUA hψc hψ1 π hs B d) (chain hUD hψc hψ1 π hs B (d + 1)) (lat0 k (N - 2 - d)) hL (isLattice_standard_lattice _)
    hAt hD).2 c hc hne
  intro v w
  rw [hc, h0, zero_mul]
end PositivityTheory.RgUd.Form.U.Asm
