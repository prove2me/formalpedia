-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.tens_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:27:17.045131+00:00
-- url     : https://prove2.me/submissions/810e7385-9f22-4fa8-92a3-1cf8ee49a3fc

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution {Λ : Lat ξ Ω} {p : Cpt ξ} {t : Ω} (h : Λ.IsGenAt p t) (n : ℤ) :
    Lat.tens (fun _ : Unit => Λ) (fun _ => n) p = Submodule.span (regAt ξ p) {t ^ n} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu, e⟩ := Flat.ZUnit.exists_of_span_eq (hs ()).1 ((hs ()).2.symm.trans h.2)
    have hun : (u ^ n) ∈ regAt ξ p := by
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · simpa using (Flat.ZUnit.pow hu m).2.1
      · simpa using (Flat.ZUnit.pow (Flat.ZUnit.inv hu) m).2.1
    have : ∏ i : Unit, s i ^ n = (⟨u ^ n, hun⟩ : regAt ξ p) • t ^ n := by
      show _ = u ^ n * t ^ n
      simp [e, mul_zpow]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rintro _ rfl
    exact Submodule.subset_span ⟨fun _ => t, fun _ => h, by simp⟩
end GlobalTheory.CompanionTheory.Ar.FlagPull
