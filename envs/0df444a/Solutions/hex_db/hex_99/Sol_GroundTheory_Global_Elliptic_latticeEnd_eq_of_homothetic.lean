-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.latticeEnd_eq_of_homothetic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:48:10.69011+00:00
-- url     : https://prove2.me/submissions/ee29061d-deea-486b-831e-beae57b82da3

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : (L'.lattice : Set ℂ) = (c * ·) '' L.lattice) : latticeEnd L' = latticeEnd L := by
  have hmem : ∀ z, z ∈ L'.lattice ↔ ∃ l ∈ L.lattice, c * l = z := fun z ↦ by
    rw [← SetLike.mem_coe, h]; rfl
  ext α
  show (∀ l ∈ L'.lattice, α * l ∈ L'.lattice) ↔ (∀ l ∈ L.lattice, α * l ∈ L.lattice)
  constructor
  · intro hα l hl
    obtain ⟨l', hl', e⟩ := (hmem _).1 (hα (c * l) ((hmem _).2 ⟨l, hl, rfl⟩))
    have : l' = α * l := mul_left_cancel₀ hc (by rw [e]; ring)
    rwa [← this]
  · intro hα l hl
    obtain ⟨l', hl', rfl⟩ := (hmem l).1 hl
    exact (hmem _).2 ⟨α * l', hα l' hl', by ring⟩
end GroundTheory.Global.Elliptic
