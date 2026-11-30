-- Prove2me | solution 1 for GlobalTheory.sec_generates_of_ne_zero_on_closed_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:39.701225+00:00
-- url     : https://prove2.me/submissions/412bb023-ed59-4f04-9ef5-5176f0f5599f

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_a2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SecGeneratesOfNeZeroOnClosedFibre
import Theorems.hex_f9.hex_d1.Thm_P2M_GlobalTheory_SecLineGen_constFn_mul__d2cf751ec200
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_SecLineGen_apply_mem_basicOpen_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open SecLineGen
namespace GlobalTheory
theorem _root_.solution :
    ∀ (V : Type) [CommRing V] [IsLocalRing V] (X : Scheme.{0}) (π : X ⟶ Sp V) (L : LB X) (θ θ' : LB.Sec L), (∀ σ : LB.Sec L, ∃! a : V, ∀ i, σ.f i = constFn π _ a * θ.f i) → (∃ (g : X) (i : L.ι), π g = IsLocalRing.closedPoint V ∧ g ∈ X.basicOpen (θ'.f i)) → (∃ u : Vˣ, ∀ i, θ'.f i = constFn π _ (u : V) * θ.f i) ∧ ∀ σ : LB.Sec L, ∃! a : V, ∀ i, σ.f i = constFn π _ a * θ'.f i := by
  intro V _ _ X π L θ θ' hθ hpt
  obtain ⟨g, i, hgc, hgi⟩ := hpt
  obtain ⟨a, ha, -⟩ := hθ θ'

  have hmem : g ∈ X.basicOpen (constFn π (L.U i) a) := by
    have h := hgi
    rw [ha i, Scheme.basicOpen_mul] at h
    exact h.1

  have hu : IsUnit a := by
    by_contra hna
    have h1 := SecLineGen.apply_mem_basicOpen_of_mem π _ a g hmem
    rw [hgc] at h1
    have h2 : a ∉ (IsLocalRing.closedPoint V).asIdeal := (PrimeSpectrum.mem_basicOpen _ _).1 h1
    have hmax : a ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal a).2 hna
    first | exact h2 hmax | exact h2 (by simpa using hmax)
  obtain ⟨u, rfl⟩ := hu
  refine ⟨⟨u, fun j => ha j⟩, ?_⟩
  intro σ
  obtain ⟨b, hb, hbu⟩ := hθ σ
  refine ⟨b * ↑u⁻¹, ?_, ?_⟩
  · intro j
    rw [hb j, ha j, ← _root_.mul_assoc, ← SecLineGen.constFn_mul', _root_.mul_assoc b, Units.inv_mul, _root_.mul_one]
  · intro c hc
    have key : c * ↑u = b := hbu (c * ↑u) (fun j => by
      rw [hc j, ha j, ← _root_.mul_assoc, ← SecLineGen.constFn_mul'])
    rw [← key, _root_.mul_assoc, Units.mul_inv, _root_.mul_one]
end GlobalTheory
