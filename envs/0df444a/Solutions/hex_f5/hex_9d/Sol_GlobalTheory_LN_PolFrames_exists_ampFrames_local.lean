-- Prove2me | solution 1 for GlobalTheory.LN.PolFrames.exists_ampFrames_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:58.548505+00:00
-- url     : https://prove2.me/submissions/3339259e-a1de-4118-b668-b71f79ea31bd

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Theorems.hex_2c.hex_43.Thm_GlobalTheory_LN_PolFrames_basisAlong_one
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_LN_PolFrames_exists_local_basisAlong
import Theorems.hex_c3.hex_d2.Thm_GlobalTheory_LN_PolFrames_exists_lin_unit
import Theorems.hex_e0.hex_4f.Thm_GlobalTheory_exists_sec_oneTerm
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN GlobalTheory.LN.PolFrames
variable {S : Scheme.{0}} (G : Over S) (L : LB G.left) (N : ℕ) {T T' : Over S} (h : T' ⟶ T)
namespace GlobalTheory.LN.PolFrames
theorem _root_.solution (hS : SecBaseChangeSt) (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (P : PolAV (Sp R)) (hN : 1 ≤ N) :
    ∃ F : AmpFrames P.A P.L N, F.A = Inh.trivLB (Sp R) ∧ F.n = N ^ P.g ∧ F.r = 0 ∧ F.s = 0 := by
  obtain ⟨U, hU, th, hth⟩ := exists_local_basisAlong 1 hS P le_rfl (IsLocalRing.closedPoint R)
  obtain rfl : U = ⊤ := eq_top_of_closedPoint_mem U hU
  obtain ⟨U, hU, b, hb⟩ := exists_local_basisAlong N hS P hN (IsLocalRing.closedPoint R)
  obtain rfl : U = ⊤ := eq_top_of_closedPoint_mem U hU
  have hA : IsAmpleLB (Inh.trivLB (Sp R)) := isAmpleLB_of_isAffine (Inh.trivLB_isLB _)
  have h1 : 1 ^ P.g = 1 := one_pow _
  let k₀ : Fin (1 ^ P.g) := Fin.cast h1.symm 0
  refine ⟨⟨Inh.trivLB (Sp R), hA.isLB, fun z => ?_, N ^ P.g, fun _ => th k₀, fun _ => b, 0, 0,
    fun i j => ⟨1, 1, ?_, fun k => ?_, ?_⟩, fun i V _ _ _ _ χ _ => ⟨?_, hb V χ⟩⟩, rfl, rfl, rfl, rfl⟩
  · obtain ⟨n, hn, s, hs⟩ := hA.exists_affine z
    obtain ⟨s', e, -⟩ := exists_sec_oneTerm _ (K' := Fin 1) (e' := (n : ℤ)) rfl s
    exact ⟨n, s', hn, by rw [← e] at hs; exact hs⟩
  · obtain ⟨t, ht, -⟩ := exists_lin_unit P.A P.L 1 _ P.isLB th k₀
    exact ⟨t, ht, ht⟩
  · exact exists_lin_unit P.A P.L N _ P.isLB b k
  · rw [zpow_zero, zpow_zero, _root_.mul_one]
    exact map_one _
  · exact basisAlong_one P.A P.L 1 _ h1 th k₀ (hth V χ)
end GlobalTheory.LN.PolFrames
