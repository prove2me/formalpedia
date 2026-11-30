-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.ret_hopf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:15:56.977961+00:00
-- url     : https://prove2.me/submissions/ce7f56bf-5cea-4124-899f-ac4ae3634411

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
namespace PositivityTheory.HtPt.Re
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], ∀ AA : HopfOrder (C := C) R N, ∀ (N' : Type) [AddCommGroup N'] [Fintype N'] [DecidableEq N'], ∀ (ι : N' →+ N) (π : N →+ N'), (∀ y, π (ι y) = y) → (∀ g ∈ AA.carrier, (fun x => g (ι (π x))) ∈ AA.carrier) → (∃ A' : HopfOrder (C := C) R N', A'.carrier = AA.carrier.map (LinearMap.funLeft R C (ι : N' → N))) ∧ (∀ h ∈ AA.carrier.map (LinearMap.funLeft R C (ι : N' → N)), (fun x => h (π x)) ∈ AA.carrier) ∧ ∀ K' : AddSubgroup N', GenAF p AA.carrier (K'.map ι) → GenAF p (AA.carrier.map (LinearMap.funLeft R C (ι : N' → N))) K' := by
  intro p _ C _ _ _ v R _ _ hv hp N _ _ _ AA N' _ _ _ ι π hπ hst
  classical
  have hinj : Function.Injective ι := fun a b h => by rw [← hπ a, h, hπ b]
  have hpull : ∀ h ∈ AA.carrier.map (LinearMap.funLeft R C (ι : N' → N)),
      (fun x => h (π x)) ∈ AA.carrier := by
    rintro h ⟨g, hg, rfl⟩
    exact hst g hg
  refine ⟨?_, hpull, ?_⟩
  · letI : Fintype ι.range := AddSubgroup.instFintypeSubtypeMemOfDecidablePred ι.range
    obtain ⟨⟨AK, hAK⟩, -⟩ := h2 C R v hv N ι.range AA
    refine ⟨hopfPull (AddMonoidHom.ofInjective hinj) AK, ?_⟩
    show AK.carrier.map _ = _
    rw [hAK, ← Submodule.map_comp]
    rfl
  · intro K' hG h hh
    have h1 : (fun x => h (π x)) ∈ invFun AA.carrier (K'.map ι) := by
      refine ⟨hpull h hh.1, ?_⟩
      rintro x k ⟨k', hk', rfl⟩
      show h (π (x + ι k')) = h (π x)
      rw [map_add, hπ]
      exact hh.2 _ _ hk'
    have h2 := hG h1
    let φ : (N → C) →ₐ[R] (N' → C) := AlgHom.pi (fun y => Pi.evalAlgHom R (fun _ : N => C) (ι y))
    have hφ : ∀ g y, φ g y = g (ι y) := fun _ _ => rfl
    have h3 : φ (fun x => h (π x)) = h := by
      funext y; rw [hφ]; simp only [hπ]
    have h4 : (Algebra.adjoin R ((afFun p (invFun AA.carrier (K'.map ι)) : Submodule R (N → C)) :
        Set (N → C))).map φ ≤ Algebra.adjoin R ((afFun p (invFun (AA.carrier.map
          (LinearMap.funLeft R C (ι : N' → N))) K') : Submodule R (N' → C)) : Set (N' → C)) := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨g, ⟨⟨hg1, hg2⟩, hg3⟩, rfl⟩
      refine ⟨⟨⟨g, hg1, rfl⟩, fun y k hk => ?_⟩, fun x y => ?_⟩
      · rw [hφ, hφ, map_add]; exact hg2 _ _ ⟨k, hk, rfl⟩
      · rw [hφ, hφ, hφ, map_add]; exact hg3 _ _
    rw [← h3]
    exact h4 ⟨_, h2, rfl⟩
end PositivityTheory.HtPt.Re
