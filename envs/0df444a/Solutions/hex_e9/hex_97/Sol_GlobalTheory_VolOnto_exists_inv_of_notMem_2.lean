-- Prove2me | solution 2 for GlobalTheory.VolOnto.exists_inv_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:24.088354+00:00
-- url     : https://prove2.me/submissions/0d1df0a3-3f83-42fb-896d-53597c47082d

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixHomLatticeLeSpanIdealHomImage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
variable {O E W Qq : Type} [CommRing O] [IsDedekindDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq]
namespace GlobalTheory.VolOnto
theorem _root_.solution (P : HeightOneSpectrum O) {p : ℕ} (ρ : E →+* Qq) (hp : Irreducible (p : W))
    (h1 : ∀ x : O, ∃ y : W, ρ (algebraMap O E x) = algebraMap W Qq y ∧ (x ∈ P.asIdeal ↔ (p : W) ∣ y))
    {s : O} (hs : s ∉ P.asIdeal) : ∃ u : W, algebraMap W Qq u * ρ (algebraMap O E s) = 1 := by
  obtain ⟨y, hy, hi⟩ := h1 s
  have hnd : ¬ (p : W) ∣ y := fun h => hs (hi.2 h)
  have hu : IsUnit y := by
    by_contra hu
    have hm : y ∈ IsLocalRing.maximalIdeal W := (IsLocalRing.mem_maximalIdeal _).2 hu
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hp] at hm
    exact hnd (Ideal.mem_span_singleton.1 hm)
  obtain ⟨u, rfl⟩ := hu
  refine ⟨(u⁻¹ : Wˣ), ?_⟩
  rw [hy, ← map_mul, Units.inv_mul, map_one]
end GlobalTheory.VolOnto
