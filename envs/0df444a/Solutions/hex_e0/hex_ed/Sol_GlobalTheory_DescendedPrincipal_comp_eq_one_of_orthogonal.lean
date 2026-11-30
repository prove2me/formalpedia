-- Prove2me | solution 1 for GlobalTheory.DescendedPrincipal.comp_eq_one_of_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:40.805741+00:00
-- url     : https://prove2.me/submissions/84304eb6-4910-4072-8a3c-f02e45eafb7c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Theorems.hex_08.hex_53.Thm_GlobalTheory_DescendedPrincipal_exists_theta_one
import Theorems.hex_e8.hex_b3.Thm_GlobalTheory_DescendedPrincipal_weilIs_one_right
import Theorems.hex_37.hex_6e.Thm_GlobalTheory_DescendedPrincipal_pow_eq_one_of_weilIs
import Theorems.hex_9e.hex_03.Thm_GlobalTheory_DescendedPrincipal_mem_of_orthogonal
import Theorems.hex_e9.hex_5f.Thm_GlobalTheory_DescendedPrincipal_weilIs_of_ker
import Theorems.hex_b4.hex_ee.Thm_GlobalTheory_CommPairing_weilIs_symm
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DescendedPrincipal
open CommutatorPairing
variable {k : Type} [Field k] {P : PolAV (Sp k)} {n : ℕ} {B : Over (Sp k)} [GrpObj B] {ψ : P.A ⟶ B} [IsMonHom ψ]
  {M : LB B.left}
namespace GlobalTheory.DescendedPrincipal
theorem _root_.solution [IsAlgClosed k] [CharZero k] (hL : Laws) (hn : 0 < n) (hB : IsAbelianScheme B)
    (hM : M.IsLB) (hc : Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ P.A // x ≫ ψ = 1} = n ^ P.g)
    (hw : LBIso (abelian₂ P.A (lbPow P.L n)) (abelian₂ P.A (M.pull ψ.left))) {x : 𝟙_ (Over (Sp k)) ⟶ P.A} (hx : x ^ n = 1)
    (ho : ∀ c : 𝟙_ (Over (Sp k)) ⟶ P.A, c ≫ ψ = 1 → WeilIs P.A P.L n x c 1) : x ≫ ψ = 1 := by
  have := P.isAb.comm
  have hG := hL.globalFns
  have hnk : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have iso : ∀ c c' : 𝟙_ (Over (Sp k)) ⟶ P.A, c ≫ ψ = 1 → c' ≫ ψ = 1 → WeilIs P.A P.L n c c' 1 := fun c c' h h' =>
    weilIs_of_ker hG hM hw (by
      rw [h]
      exact weilIs_one_right hG hB hM fun p => ⟨⊤, trivial, (exists_theta_one hM _).imp fun θ e =>
        e.1.trans (MonObj.comp_one _).symm⟩) h'
  let G : Subgroup (𝟙_ (Over (Sp k)) ⟶ P.A) := (powMonoidHom n).ker
  have hGc : Nat.card G = n ^ (2 * P.g) := (hL.mulN _ P n hn).2.2.2.2 k (𝟙 _) hnk
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hGc]; exact pow_ne_zero _ hn.ne')
  obtain ⟨hex, hmul, -, -⟩ := hL.weil _ P n (𝟙_ (Over (Sp k)))
  choose v hv using fun a b : G => (hex a.1 b.1 a.2 b.2).exists
  have un : ∀ {a b : G} {c}, WeilIs P.A P.L n a.1 b.1 c → v a b = c := fun h =>
    weilIs_unique hG P.isAb P.isLB (hv _ _) h
  let κ : Γ((𝟙_ (Over (Sp k))).left, ⊤)ˣ →* kˣ := Units.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom.toMonoidHom
  have hι : Function.Injective κ :=
    Units.map_injective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1
  have ml : ∀ a a' b : G, v (a * a') b = v a b * v a' b := fun a a' b => un (hmul _ _ _ _ _ (hv a b) (hv a' b))
  have sy : ∀ a b : G, v a b = (v b a)⁻¹ := fun a b => un (CommPairing.weilIs_symm P.isLB (hv b a))
  let e : G →* G →* kˣ := MonoidHom.mk' (fun a => MonoidHom.mk' (fun b => κ (v a b)) fun b b' => by
      rw [← map_mul, sy, ml, mul_inv, ← sy, ← sy]) fun a a' => MonoidHom.ext fun b => by
    show κ _ = κ _ * κ _
    rw [ml, map_mul]
  have e1 : ∀ {a b : G}, WeilIs P.A P.L n a.1 b.1 1 → e a b = 1 := fun h => (congrArg κ (un h)).trans (map_one κ)
  let ρ : (𝟙_ (Over (Sp k)) ⟶ P.A) →* (𝟙_ (Over (Sp k)) ⟶ B) :=
    MonoidHom.mk' (· ≫ ψ) fun a b => MonObj.mul_comp a b ψ
  have le : ρ.ker ≤ G := fun c h => pow_eq_one_of_weilIs hL.kerPow P hn (iso c c h h)
  have hC : Nat.card (ρ.ker.subgroupOf G) = n ^ P.g :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv).trans hc
  exact mem_of_orthogonal e (fun a ha => Subtype.ext (hL.weilNondeg k P n hnk a.1 a.2 fun y hy => by
      have : v a ⟨y, hy⟩ = 1 := hι ((ha ⟨y, hy⟩).trans (map_one κ).symm)
      exact this ▸ hv a ⟨y, hy⟩)) (ρ.ker.subgroupOf G) (by rw [hGc, hC, ← pow_add, two_mul])
    (fun c h c' h' => e1 (iso _ _ h h')) (x := ⟨x, hx⟩) (fun c h => e1 (ho _ h))
end GlobalTheory.DescendedPrincipal
