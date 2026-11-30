-- Prove2me | Theorems.hex_1a.hex_18.Thm_PolyaBridge_mem_partialEigenspace_iff
-- name    : PolyaBridge.mem_partialEigenspace_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:15:17.083825+00:00
-- url     : https://prove2.me/theorems/1a185e55-1d46-440d-a484-82cb925ad4fc
-- title:
--   Polya Bridge: mem partial Eigenspace iff
-- statement:
--   The Polya Bridge construction uses the mem partial Eigenspace iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8404-L8417
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8404-L8417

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
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge
variable {𝕜 H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]

theorem PolyaBridge.mem_partialEigenspace_iff (A : H →ₗ.[𝕜] H) (lam : 𝕜) (x : H) :
    x ∈ partialEigenspace A lam ↔
      ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = lam • x := by sorry
