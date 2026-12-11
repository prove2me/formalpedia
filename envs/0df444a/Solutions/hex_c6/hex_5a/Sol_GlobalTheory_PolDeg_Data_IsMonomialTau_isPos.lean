-- Prove2me | solution 1 for GlobalTheory.PolDeg.Data.IsMonomialTau.isPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T04:58:21.991773+00:00
-- url     : https://prove2.me/submissions/e6b102cc-9e02-4d10-ad36-ae2604c1c04b

import Mathlib
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg
attribute [instance] Data.grp Data.comm Data.addX Data.freeX Data.finX
variable {R : Type} [CommRing R] [IsDomain R] {R' : Type} [CommRing R'] [IsDomain R']
namespace GlobalTheory.PolDeg
namespace Data.IsMonomialTau
theorem _root_.solution {Q : Data R} {m : ℕ} {t : Fin m → R} {β : Fin m → LinearMap.BilinForm ℤ Q.X}
    (h : Q.IsMonomialTau t β) {I : Ideal R} (ht : ∀ i, t i ∈ I) (h₀ : ∀ i y, 0 ≤ β i y y)
    (h₁ : ∀ y, y ≠ 0 → ∃ i, 0 < β i y y) : Q.IsPos I := fun y hy => by
  obtain ⟨k, hk, hc⟩ := h y y
  obtain ⟨i, hi⟩ := h₁ y hy
  refine ⟨∏ i, t i ^ (β i y y).toNat, Ideal.mem_of_dvd I (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    (I.pow_mem_of_mem (ht i) _ (by omega)), k, ?_, hc⟩
  rw [hk, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg (h₀ i y)]
end Data.IsMonomialTau
end GlobalTheory.PolDeg
