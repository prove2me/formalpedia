-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.e_symm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:46:11.035938+00:00
-- url     : https://prove2.me/submissions/139a89e2-4b59-47b2-84db-528c1c6e2271

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
  (B : LocBridge l E Ω Gw O) (B' : LocBridge l E Ω Gw O') {g : GQ l} (hg : ∀ x, g (B.j x) = B'.j x)
include hg
namespace GlobalTheory.Pst.BridgeInd
theorem _root_.solution (h : ↥(GK B.Kw)) (h' : ↥(GK B'.Kw)) (hh : (h' : GQ l) = g * h * g⁻¹) :
    B'.e.symm h' = B.e.symm h := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply B'.j.injective
  have h1 := B'.e_comm (B'.e.symm h') x
  have h2 := B.e_comm (B.e.symm h) x
  rw [MulEquiv.apply_symm_apply] at h1 h2
  rw [← h1, hh, ← hg, ← hg]
  show g ((h : GQ l) (g⁻¹ (g (B.j x)))) = g (B.j _)
  rw [show g⁻¹ (g (B.j x)) = B.j x from g.symm_apply_apply _, h2]
end GlobalTheory.Pst.BridgeInd
