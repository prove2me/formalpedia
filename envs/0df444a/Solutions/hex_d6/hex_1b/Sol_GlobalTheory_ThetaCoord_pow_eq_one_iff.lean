-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.pow_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:40:04.224859+00:00
-- url     : https://prove2.me/submissions/419125a6-112e-4a8e-8010-1a9c6eb6e5ad

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_d8.hex_81.Thm_GlobalTheory_ThetaCoord_lab_zero
import Theorems.hex_4e.hex_3e.Thm_GlobalTheory_ThetaCoord_lab_nsmul
import Theorems.hex_cf.hex_6e.Thm_GlobalTheory_ThetaCoord_lab_pow
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {P : PolAV (Spec (CommRingCat.of K))} {M d e : ℕ}
    [NeZero M] (hM : M = d * e) {ze : Γ(Spec (CommRingCat.of K), ⊤)ˣ} (lev : Level P M ze) {g : ℕ} (hg : P.g = g)
    (x : baseOver _ ⟶ P.A) : x ^ d = 1 ↔ ∃ a, levelPoint lev hg a ^ e = x := by
  subst hg
  have := P.isAb.comm
  have h := lev.torsion
  have E : ∀ c : Fin (2 * P.g) → ℕ, linComb (fun i => (Over.homMk (𝟙 _) (by simp) : Over.mk (𝟙 _) ⟶ baseOver _) ≫ lev.pt i) c =
      linComb lev.pt c := fun c => congrArg (linComb · _) (funext fun i => Category.id_comp (lev.pt i))
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := lev.span K (𝟙 _) x (by rw [hM, pow_mul, hx, one_pow])
    replace hc := (E _).symm.trans hc
    let a : Fin (2 * P.g) → ZMod M := fun i => (c i : ℕ)
    have ha : lab lev.pt a = x :=
      (congrArg (linComb _) (funext fun i => ZMod.val_cast_of_lt (c i).2)).trans hc
    have h₀ := lev.indep K (𝟙 _) (fun i => ⟨((d • a) i).val, ZMod.val_lt _⟩)
      (fun i => ⟨(0 : ZMod M).val, ZMod.val_lt _⟩) ((E _).trans
        ((((lab_nsmul h d a).trans (ha ▸ hx)).trans (lab_zero (M := M)).symm).trans (E _).symm))
    have hd : 0 < d := Nat.pos_of_ne_zero fun h => NeZero.ne M (by rw [hM, h, zero_mul])
    have h₁ : ∀ i, e ∣ (c i : ℕ) := fun i => by
      have q : (d • a) i = 0 := ZMod.val_injective M (congrArg Fin.val (congrFun h₀ i))
      rw [Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at q
      exact Nat.dvd_of_mul_dvd_mul_left hd (hM ▸ q)
    refine ⟨fun i => ((c i : ℕ) / e : ℕ), ((lab_nsmul h e _).symm.trans (congrArg _ (funext fun i => ?_))).trans ha⟩
    rw [Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (h₁ _)]
    rfl
  · rintro ⟨a, rfl⟩
    rw [← pow_mul, Nat.mul_comm, ← hM]
    exact lab_pow h a
end GlobalTheory.ThetaCoord
