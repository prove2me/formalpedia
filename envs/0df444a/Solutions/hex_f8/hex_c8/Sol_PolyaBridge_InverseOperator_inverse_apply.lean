-- Prove2me | solution 1 for PolyaBridge.InverseOperator.inverse_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:30.1721+00:00
-- url     : https://prove2.me/submissions/b9be96ae-d7ce-490e-a824-bc01bc602f64

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.InverseOperator
theorem _root_.solution (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (u : (operator K).domain) : K (operator K u) = (u : H) := by
  obtain ⟨f, hf⟩ : ∃ f, K f = (u : H) := by
    have hu := u.property
    simp only [domain] at hu
    exact hu
  have hu : u = domainVector K f := Subtype.ext hf.symm
  rw [hu, apply_vector K hKinj]
  rfl
end PolyaBridge.InverseOperator
