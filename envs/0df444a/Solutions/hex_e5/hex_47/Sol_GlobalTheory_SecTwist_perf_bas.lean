-- Prove2me | solution 1 for GlobalTheory.SecTwist.perf_bas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:52:39.486575+00:00
-- url     : https://prove2.me/submissions/41740f47-cbc3-470e-97a8-ce7d3698ffc7

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
import Theorems.hex_61.hex_1a.Thm_GlobalTheory_SecTwist_cstHom_apply
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_SecTwist_cmb_of_loc
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_SecTwist_sec_ext_loc
import Theorems.hex_3e.hex_8f.Thm_GlobalTheory_SecTwist_perf_sec
import Theorems.hex_83.hex_f9.Thm_GlobalTheory_SecTwist_perf_cover
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.SecTwist
theorem _root_.solution {f : X ⟶ Spec (CommRingCat.of R)} {M : LB X} (Q : Perf f M) (g : R →+* R') {π : X' ⟶ X}
    {f' : X' ⟶ Spec (CommRingCat.of R')} (h : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
    {n : ℕ} (B : Matrix (Fin Q.a) (Fin n) R) (hB : Q.D₀ * B = 0)
    (hu : ∀ v : Fin Q.a → R', (Q.D₀.map g).mulVec v = 0 → ∃! z : Fin n → R', (B.map g).mulVec z = v) :
    ∃ b : Fin n → LB.Sec (M.pull π), Bas f' _ b := by
  obtain ⟨E, hE⟩ := perf_sec Q g h
  have ker : ∀ z : Fin n → R', (Q.D₀.map g).mulVec ((B.map g).mulVec z) = 0 := fun z => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hB, Matrix.map_zero _ (map_zero g), Matrix.zero_mulVec]
  let b : Fin n → LB.Sec (M.pull π) := fun l => E ⟨_, ker (Pi.single l 1)⟩
  have cm : ∀ z i y, π y ∈ Q.W i → CmbAt f' b z (E ⟨_, ker z⟩) (fun _ => Q.ch i) y := by
    intro z i y hy
    unfold CmbAt
    simp only [b, hE _ i _ (𝟙 X') y hy, Category.id_comp, ← cstHom_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← _root_.mul_assoc, ← map_mul]
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    simp [Matrix.mulVec, dotProduct, mul_comm, Pi.single_apply]
  refine ⟨b, fun s => ?_⟩
  obtain ⟨v, rfl⟩ := E.surjective s
  have key : ∀ z, Cmb f' b z (E v) ↔ (B.map g).mulVec z = v.1 := fun z => ⟨fun hc => by
    have : E ⟨_, ker z⟩ = E v := sec_ext_loc fun y => by
      obtain ⟨i, hi⟩ := perf_cover Q (π y)
      have hm : y ∈ (M.pull π).U (fun _ => Q.ch i) := mem_pull.2 (Q.le i hi)
      exact ⟨_, hm, (cm z i y hi).trans (hc _ y hm).symm⟩
    exact congrArg Subtype.val (E.injective this), fun hz => by
    obtain rfl : ⟨_, ker z⟩ = v := Subtype.ext hz
    refine cmb_of_loc fun y => ?_
    obtain ⟨i, hi⟩ := perf_cover Q (π y)
    exact ⟨_, mem_pull.2 (Q.le i hi), cm z i y hi⟩⟩
  simpa only [key] using hu v.1 v.2
end GlobalTheory.SecTwist
