-- Prove2me | solution 1 for GlobalTheory.KS.Sym.exists_square_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:16:12.978563+00:00
-- url     : https://prove2.me/submissions/06fdf068-ac8b-48c3-93ee-66c4257d5534

import Mathlib
import Definitions.hex_40.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstFnCompSpMap
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_ce.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CechPrimitive
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSymmOfSquare
import Definitions.hex_a5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDerOfIsPushout
import Definitions.hex_e6.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsLieCombZero
import Definitions.hex_13.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSquareOfIsGrpPullback
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSymmOfKsCoc
import Theorems.hex_a4.hex_e2.Thm_GlobalTheory_KS_Sym_pbT_coc
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_53.hex_3a.Thm_GlobalTheory_KS_Primitive_pbT_coc
import Theorems.hex_9b.hex_99.Thm_GlobalTheory_KS_Square_rsT_pbT
import Theorems.hex_16.hex_7b.Thm_GlobalTheory_KS_Square_rsT_rsT
import Theorems.hex_09.hex_12.Thm_GlobalTheory_KS_Square_rsT_sub
import Theorems.hex_30.hex_c9.Thm_GlobalTheory_KS_Sym_Der_dl_coc
import Theorems.hex_0e.hex_a9.Thm_GlobalTheory_KS_Sym_Der_rsT_dl
import Theorems.hex_0d.hex_5e.Thm_GlobalTheory_KS_Sym_der_tr
import Theorems.hex_b0.hex_6b.Thm_GlobalTheory_KS_Sym_dl_diff
import Theorems.hex_7c.hex_d6.Thm_GlobalTheory_KS_rsT_pbT
import Theorems.hex_e9.hex_04.Thm_GlobalTheory_KS_rsT_rsT
import Theorems.hex_b2.hex_74.Thm_GlobalTheory_KS_rsT_sub
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.Sym
namespace GlobalTheory.KS.Sym
theorem _root_.solution {K R : Type} [Field K] [CommRing R] {g : ℕ} {X X₂ Y Z : Scheme.{0}} {m : Y ⟶ X}
    {D : R → K} {q₂ : Z ⟶ Sp K} {s₂ : X₂ ⟶ Sp R} {m₂ : Z ⟶ X₂} {π₀ π₁ π₂ : X₂ ⟶ X} {p₀ p₁ p₂ : Z ⟶ Y}
    (sq₀ : m₂ ≫ π₀ = p₀ ≫ m) (sq₁ : m₂ ≫ π₁ = p₁ ≫ m) (sq₂ : m₂ ≫ π₂ = p₂ ≫ m) {L : LB X} (hL : L.IsLB)
    {d₂ : L.ι → L.ι → ∀ O : X₂.Opens, Γ(X₂, O) → Γ(Z, m₂ ⁻¹ᵁ O)}
    (hd₂ : ∀ i j, LocDerK q₂ s₂ m₂ D (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j))
    {θ φ : Fin g → C1 (fun i => m ⁻¹ᵁ L.U i)} {dd : Fin g → ∀ O : Y.Opens, Γ(Y, O) → Γ(Y, O)}
    (hφ : IsDlog m L dd φ) (hc : ∀ a, IsCoc _ (φ a))
    {w w' : Fin g → ∀ O : Z.Opens, Γ(Z, O) → Γ(Z, O)} (hw : ∀ a, IsVF q₂ (w a)) (hw' : ∀ a, IsVF q₂ (w' a))
    (w₀ : ∀ a (V : Y.Opens) (h : Γ(Y, V)) O, O ≤ p₀ ⁻¹ᵁ V → w a O (pbT p₀ h O) = pbT p₀ (dd a V h) O)
    (w₁ : ∀ a (V : Y.Opens) (h : Γ(Y, V)) O, O ≤ p₁ ⁻¹ᵁ V → w a O (pbT p₁ h O) = pbT p₁ (dd a V h) O)
    (w₂ : ∀ a (V : Y.Opens) (h : Γ(Y, V)) O, O ≤ p₂ ⁻¹ᵁ V → w a O (pbT p₂ h O) = 0)
    (w₀' : ∀ a (V : Y.Opens) (h : Γ(Y, V)) O, O ≤ p₀ ⁻¹ᵁ V → w' a O (pbT p₀ h O) = pbT p₀ (dd a V h) O)
    (w₂' : ∀ a (V : Y.Opens) (h : Γ(Y, V)) O, O ≤ p₂ ⁻¹ᵁ V → w' a O (pbT p₂ h O) = pbT p₂ (dd a V h) O)
    (w₁' : ∀ a (V : Y.Opens) (h : Γ(Y, V)) O, O ≤ p₁ ⁻¹ᵁ V → w' a O (pbT p₁ h O) = 0)
    (df : ∀ i i' j O, O ≤ π₁ ⁻¹ᵁ (L.U i ⊓ L.U i') ⊓ π₂ ⁻¹ᵁ L.U j → ∀ f : Γ(X₂, O),
      d₂ i' j O f - d₂ i j O f = ∑ a, pbT p₁ (θ a i i') _ * w a _ (pbT m₂ f _))
    (df' : ∀ i j j' O, O ≤ π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ (L.U j ⊓ L.U j') → ∀ f : Γ(X₂, O),
      d₂ i j' O f - d₂ i j O f = ∑ a, pbT p₂ (θ a j j') _ * w' a _ (pbT m₂ f _))
    (V : L.ι × L.ι × L.ι → Z.Opens)
    (hV : ∀ α, V α ≤ p₀ ⁻¹ᵁ m ⁻¹ᵁ L.U α.1 ⊓ p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U α.2.1 ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U α.2.2)
    (prim : ∀ a, IsCob V (fun α β => pbT p₀ (φ a α.1 β.1) _ - pbT p₁ (φ a α.2.1 β.2.1) _ -
      pbT p₂ (φ a α.2.2 β.2.2) _)) :
    ∃ (k : ∀ i j, C1 (fun α => p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α))
      (e : Fin g → ∀ j α, Γ(Z, p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α)) (e' : Fin g → ∀ i α, Γ(Z, p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ V α)),
      (∀ i j, IsCoc _ (k i j)) ∧
      (∀ a j j' α O, O ≤ p₂ ⁻¹ᵁ (m ⁻¹ᵁ L.U j ⊓ m ⁻¹ᵁ L.U j') ⊓ V α →
        rsT (e a j' α) O - rsT (e a j α) O = pbT p₂ (φ a j j') O) ∧
      (∀ a i i' α O, O ≤ p₁ ⁻¹ᵁ (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i') ⊓ V α →
        rsT (e' a i' α) O - rsT (e' a i α) O = pbT p₁ (φ a i i') O) ∧
      (∀ i i' j α β O, O ≤ p₁ ⁻¹ᵁ (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i') ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α ⊓ V β →
        rsT (k i' j α β) O - rsT (k i j α β) O = ∑ a, pbT p₁ (θ a i i') O * (rsT (e a j α) O - rsT (e a j β) O)) ∧
      (∀ i j j' α β O, O ≤ p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ (m ⁻¹ᵁ L.U j ⊓ m ⁻¹ᵁ L.U j') ⊓ V α ⊓ V β →
        rsT (k i j' α β) O - rsT (k i j α β) O = ∑ a, pbT p₂ (θ a j j') O * (rsT (e' a i α) O - rsT (e' a i β) O)) := by
  classical
  choose b hb using prim
  have hQ : ∀ i j, p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ≤
      (𝟙 Z) ⁻¹ᵁ m₂ ⁻¹ᵁ (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) := by
    intro i j x hx
    have h1 : x ∈ (m₂ ≫ π₁) ⁻¹ᵁ L.U i := by rw [sq₁]; exact hx.1
    have h2 : x ∈ (m₂ ≫ π₂) ⁻¹ᵁ L.U j := by rw [sq₂]; exact hx.2
    exact And.intro h1 h2
  have hDer : ∀ (n : Z ⟶ Y) (π : X₂ ⟶ X), m₂ ≫ π = n ≫ m → ∀ i j,
      Der (n ≫ m) (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j)
        (tr (𝟙 Z) m₂ π (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j)) :=
    fun n π h i j => der_tr (hd₂ i j) (𝟙 Z) π (by rw [Category.id_comp, h]) (hQ i j)
  have hC : ∀ (n : Z ⟶ Y) (π : X₂ ⟶ X) (sel : L.ι × L.ι × L.ι → L.ι), m₂ ≫ π = n ≫ m →
      (∀ α, V α ≤ (n ≫ m) ⁻¹ᵁ L.U (sel α)) → ∀ (i j : L.ι) (α β α₃ : L.ι × L.ι × L.ι),
      rsT (dl (n ≫ m) L (tr (𝟙 Z) m₂ π (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j)) (sel α) (sel β)
          ((p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β)))
        ((p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β) ⊓
          (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α₃)) +
      rsT (dl (n ≫ m) L (tr (𝟙 Z) m₂ π (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j)) (sel β) (sel α₃)
          ((p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α₃)))
        ((p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β) ⊓
          (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α₃)) =
      rsT (dl (n ≫ m) L (tr (𝟙 Z) m₂ π (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j)) (sel α) (sel α₃)
          ((p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α₃)))
        ((p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β) ⊓
          (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α₃)) := by
    intro n π sel h hs i j α β α₃
    have D := hDer n π h i j
    rw [D.rsT_dl L _ _ inf_le_left (inf_le_left.trans inf_le_left)
        (inf_le_left.trans (inf_le_right.trans (hs α))) (inf_le_right.trans (inf_le_right.trans (hs β))),
      D.rsT_dl L _ _ (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (inf_le_left.trans inf_le_left)
        (inf_le_left.trans (inf_le_right.trans (hs β))) (inf_le_right.trans (inf_le_right.trans (hs α₃))),
      D.rsT_dl L _ _ (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (inf_le_left.trans inf_le_left)
        (inf_le_left.trans (inf_le_right.trans (hs α))) (inf_le_right.trans (inf_le_right.trans (hs α₃)))]
    exact D.dl_coc hL _ _ _ (inf_le_right.trans inf_le_left)
      (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (hs α))))
      (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (hs β))))
      (inf_le_right.trans (inf_le_right.trans (hs α₃)))
  have hs0 : ∀ α, V α ≤ (p₀ ≫ m) ⁻¹ᵁ L.U α.1 := fun α => (hV α).trans (inf_le_left.trans inf_le_left)
  have hs1 : ∀ α, V α ≤ (p₁ ≫ m) ⁻¹ᵁ L.U α.2.1 := fun α => (hV α).trans (inf_le_left.trans inf_le_right)
  have hs2 : ∀ α, V α ≤ (p₂ ≫ m) ⁻¹ᵁ L.U α.2.2 := fun α => (hV α).trans inf_le_right
  have hR : ∀ (n : Z ⟶ Y) (π : X₂ ⟶ X) (sel : L.ι × L.ι × L.ι → L.ι), m₂ ≫ π = n ≫ m →
      (∀ α, V α ≤ (n ≫ m) ⁻¹ᵁ L.U (sel α)) → ∀ (i j : L.ι) (α β : L.ι × L.ι × L.ι) (O : Z.Opens),
      O ≤ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β) →
      rsT (dl (n ≫ m) L (tr (𝟙 Z) m₂ π (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j)) (sel α) (sel β)
          ((p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β))) O =
        dl (n ≫ m) L (tr (𝟙 Z) m₂ π (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j)) (sel α) (sel β) O :=
    fun n π sel h hs i j α β O hO => (hDer n π h i j).rsT_dl L _ _ hO (inf_le_left.trans inf_le_left)
      (inf_le_left.trans (inf_le_right.trans (hs α))) (inf_le_right.trans (inf_le_right.trans (hs β)))
  have hB : ∀ (α β : L.ι × L.ι × L.ι) (O : Z.Opens), O ≤ V α ⊓ V β → ∀ a,
      pbT p₀ (φ a α.1 β.1) O - pbT p₁ (φ a α.2.1 β.2.1) O - pbT p₂ (φ a α.2.2 β.2.2) O =
        rsT (b a β) O - rsT (b a α) O := by
    intro α β O hOV a
    have h0V : V α ⊓ V β ≤ p₀ ⁻¹ᵁ (m ⁻¹ᵁ L.U α.1 ⊓ m ⁻¹ᵁ L.U β.1) :=
      fun x hx => And.intro (hs0 α hx.1) (hs0 β hx.2)
    have h1V : V α ⊓ V β ≤ p₁ ⁻¹ᵁ (m ⁻¹ᵁ L.U α.2.1 ⊓ m ⁻¹ᵁ L.U β.2.1) :=
      fun x hx => And.intro (hs1 α hx.1) (hs1 β hx.2)
    have h2V : V α ⊓ V β ≤ p₂ ⁻¹ᵁ (m ⁻¹ᵁ L.U α.2.2 ⊓ m ⁻¹ᵁ L.U β.2.2) :=
      fun x hx => And.intro (hs2 α hx.1) (hs2 β hx.2)
    have := congrArg (fun s => rsT s O) (hb a α β)
    simp only [GlobalTheory.KS.Square.rsT_sub] at this
    rwa [GlobalTheory.KS.Square.rsT_pbT p₀ hOV h0V, GlobalTheory.KS.Square.rsT_pbT p₁ hOV h1V, GlobalTheory.KS.Square.rsT_pbT p₂ hOV h2V,
      GlobalTheory.KS.Square.rsT_rsT hOV inf_le_right, GlobalTheory.KS.Square.rsT_rsT hOV inf_le_left] at this
  refine ⟨fun i j α β =>
      dl (p₀ ≫ m) L (tr (𝟙 Z) m₂ π₀ (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j)) α.1 β.1 _ -
        dl (p₁ ≫ m) L (tr (𝟙 Z) m₂ π₁ (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j)) α.2.1 β.2.1 _ -
        dl (p₂ ≫ m) L (tr (𝟙 Z) m₂ π₂ (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j) (d₂ i j)) α.2.2 β.2.2 _,
    fun a j α => pbT p₂ (φ a α.2.2 j) _ - rsT (b a α) _,
    fun a i α => pbT p₁ (φ a α.2.1 i) _ - rsT (b a α) _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j α β α₃
    simp only [GlobalTheory.KS.Square.rsT_sub]
    linear_combination hC p₀ π₀ (fun α => α.1) sq₀ hs0 i j α β α₃ -
      hC p₁ π₁ (fun α => α.2.1) sq₁ hs1 i j α β α₃ - hC p₂ π₂ (fun α => α.2.2) sq₂ hs2 i j α β α₃
  · intro a j j' α O hO
    simp only [GlobalTheory.KS.Square.rsT_sub]
    have hA : O ≤ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j' ⊓ V α := fun x hx => And.intro (hO hx).1.2 (hO hx).2
    have hA' : O ≤ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α := fun x hx => And.intro (hO hx).1.1 (hO hx).2
    have hB' : p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j' ⊓ V α ≤ p₂ ⁻¹ᵁ (m ⁻¹ᵁ L.U α.2.2 ⊓ m ⁻¹ᵁ L.U j') :=
      fun x hx => And.intro (hs2 α hx.2) hx.1
    have hB'' : p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α ≤ p₂ ⁻¹ᵁ (m ⁻¹ᵁ L.U α.2.2 ⊓ m ⁻¹ᵁ L.U j) :=
      fun x hx => And.intro (hs2 α hx.2) hx.1
    rw [GlobalTheory.KS.Square.rsT_pbT p₂ hA hB', GlobalTheory.KS.Square.rsT_pbT p₂ hA' hB'',
      GlobalTheory.KS.Square.rsT_rsT hA inf_le_right, GlobalTheory.KS.Square.rsT_rsT hA' inf_le_right]
    have c1 := pbT_coc (hc a) p₂ α.2.2 j j' (O := O) (fun x hx => hs2 α (hO hx).2) (fun x hx => (hO hx).1.1)
      (fun x hx => (hO hx).1.2)
    linear_combination -c1
  · intro a i i' α O hO
    simp only [GlobalTheory.KS.Square.rsT_sub]
    have hA : O ≤ p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i' ⊓ V α := fun x hx => And.intro (hO hx).1.2 (hO hx).2
    have hA' : O ≤ p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ V α := fun x hx => And.intro (hO hx).1.1 (hO hx).2
    have hB' : p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i' ⊓ V α ≤ p₁ ⁻¹ᵁ (m ⁻¹ᵁ L.U α.2.1 ⊓ m ⁻¹ᵁ L.U i') :=
      fun x hx => And.intro (hs1 α hx.2) hx.1
    have hB'' : p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ V α ≤ p₁ ⁻¹ᵁ (m ⁻¹ᵁ L.U α.2.1 ⊓ m ⁻¹ᵁ L.U i) :=
      fun x hx => And.intro (hs1 α hx.2) hx.1
    rw [GlobalTheory.KS.Square.rsT_pbT p₁ hA hB', GlobalTheory.KS.Square.rsT_pbT p₁ hA' hB'',
      GlobalTheory.KS.Square.rsT_rsT hA inf_le_right, GlobalTheory.KS.Square.rsT_rsT hA' inf_le_right]
    have c1 := pbT_coc (hc a) p₁ α.2.1 i i' (O := O) (fun x hx => hs1 α (hO hx).2) (fun x hx => (hO hx).1.1)
      (fun x hx => (hO hx).1.2)
    linear_combination -c1
  · intro i i' j α β O hO
    simp only [GlobalTheory.KS.Square.rsT_sub]
    have hOi : O ≤ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β) :=
      fun x hx => And.intro (And.intro (And.intro (hO hx).1.1.1.1 (hO hx).1.1.2) (hO hx).1.2)
        (And.intro (And.intro (hO hx).1.1.1.1 (hO hx).1.1.2) (hO hx).2)
    have hOi' : O ≤ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i' ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i' ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β) :=
      fun x hx => And.intro (And.intro (And.intro (hO hx).1.1.1.2 (hO hx).1.1.2) (hO hx).1.2)
        (And.intro (And.intro (hO hx).1.1.1.2 (hO hx).1.1.2) (hO hx).2)
    rw [hR p₀ π₀ (fun α => α.1) sq₀ hs0 i j α β O hOi, hR p₁ π₁ (fun α => α.2.1) sq₁ hs1 i j α β O hOi,
      hR p₂ π₂ (fun α => α.2.2) sq₂ hs2 i j α β O hOi, hR p₀ π₀ (fun α => α.1) sq₀ hs0 i' j α β O hOi',
      hR p₁ π₁ (fun α => α.2.1) sq₁ hs1 i' j α β O hOi', hR p₂ π₂ (fun α => α.2.2) sq₂ hs2 i' j α β O hOi']
    have hOV : O ≤ V α ⊓ V β := fun x hx => And.intro (hO hx).1.2 (hO hx).2
    have hAα : O ≤ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α := fun x hx => And.intro (hO hx).1.1.2 (hO hx).1.2
    have hAβ : O ≤ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β := fun x hx => And.intro (hO hx).1.1.2 (hO hx).2
    have hCα : p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α ≤ p₂ ⁻¹ᵁ (m ⁻¹ᵁ L.U α.2.2 ⊓ m ⁻¹ᵁ L.U j) :=
      fun x hx => And.intro (hs2 α hx.2) hx.1
    have hCβ : p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β ≤ p₂ ⁻¹ᵁ (m ⁻¹ᵁ L.U β.2.2 ⊓ m ⁻¹ᵁ L.U j) :=
      fun x hx => And.intro (hs2 β hx.2) hx.1
    simp only [GlobalTheory.KS.Square.rsT_pbT p₂ hAα hCα, GlobalTheory.KS.Square.rsT_pbT p₂ hAβ hCβ,
      GlobalTheory.KS.Square.rsT_rsT hAα inf_le_right, GlobalTheory.KS.Square.rsT_rsT hAβ inf_le_right]
    have hQ₀ : π₁ ⁻¹ᵁ (L.U i ⊓ L.U i') ⊓ π₂ ⁻¹ᵁ L.U j ≤ π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j :=
      fun x hx => And.intro hx.1.1 hx.2
    have hQ₀' : π₁ ⁻¹ᵁ (L.U i ⊓ L.U i') ⊓ π₂ ⁻¹ᵁ L.U j ≤ π₁ ⁻¹ᵁ L.U i' ⊓ π₂ ⁻¹ᵁ L.U j :=
      fun x hx => And.intro hx.1.2 hx.2
    have hT : m₂ ⁻¹ᵁ (π₁ ⁻¹ᵁ (L.U i ⊓ L.U i') ⊓ π₂ ⁻¹ᵁ L.U j) ≤ p₁ ⁻¹ᵁ (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i') := by
      intro x hx
      have h1 : x ∈ (m₂ ≫ π₁) ⁻¹ᵁ (L.U i ⊓ L.U i') := hx.1
      rw [sq₁] at h1
      exact h1
    have hOQ : O ≤ m₂ ⁻¹ᵁ (π₁ ⁻¹ᵁ (L.U i ⊓ L.U i') ⊓ π₂ ⁻¹ᵁ L.U j) := by
      intro x hx
      have h1 : x ∈ (p₁ ≫ m) ⁻¹ᵁ (L.U i ⊓ L.U i') := (hO hx).1.1.1
      have h2 : x ∈ (p₂ ≫ m) ⁻¹ᵁ L.U j := (hO hx).1.1.2
      rw [← sq₁] at h1
      rw [← sq₂] at h2
      exact And.intro h1 h2
    have E0 := dl_diff (hd₂ i j) (hd₂ i' j) sq₀ hQ₀ hQ₀' (fun a => θ a i i') hT hw (df i i' j) 1
      (fun a V h O hO => by rw [w₀ a V h O hO, Nat.cast_one, _root_.one_mul]) hφ α.1 β.1 hOQ
      (fun x hx => hs0 α (hO hx).1.2) (fun x hx => hs0 β (hO hx).2)
    have E1 := dl_diff (hd₂ i j) (hd₂ i' j) sq₁ hQ₀ hQ₀' (fun a => θ a i i') hT hw (df i i' j) 1
      (fun a V h O hO => by rw [w₁ a V h O hO, Nat.cast_one, _root_.one_mul]) hφ α.2.1 β.2.1 hOQ
      (fun x hx => hs1 α (hO hx).1.2) (fun x hx => hs1 β (hO hx).2)
    have E2 := dl_diff (hd₂ i j) (hd₂ i' j) sq₂ hQ₀ hQ₀' (fun a => θ a i i') hT hw (df i i' j) 0
      (fun a V h O hO => by rw [w₂ a V h O hO, Nat.cast_zero, MulZeroClass.zero_mul]) hφ α.2.2 β.2.2 hOQ
      (fun x hx => hs2 α (hO hx).1.2) (fun x hx => hs2 β (hO hx).2)
    have key : ∀ a, pbT p₁ (θ a i i') O * (pbT p₂ (φ a α.2.2 j) O - rsT (b a α) O - (pbT p₂ (φ a β.2.2 j) O - rsT (b a β) O)) =
        pbT p₁ (θ a i i') O * (((1 : ℕ) : Γ(Z, O)) * pbT p₀ (φ a α.1 β.1) O) -
        pbT p₁ (θ a i i') O * (((1 : ℕ) : Γ(Z, O)) * pbT p₁ (φ a α.2.1 β.2.1) O) -
        pbT p₁ (θ a i i') O * (((0 : ℕ) : Γ(Z, O)) * pbT p₂ (φ a α.2.2 β.2.2) O) := by
      intro a
      have c1 := pbT_coc (hc a) p₂ α.2.2 β.2.2 j (O := O) (fun x hx => hs2 α (hO hx).1.2)
        (fun x hx => hs2 β (hO hx).2) (fun x hx => (hO hx).1.1.2)
      have c2 := hB α β O hOV a
      push_cast
      linear_combination (-(pbT p₁ (θ a i i') O)) * (c1 + c2)
    rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linear_combination E0 - E1 - E2
  · intro i j j' α β O hO
    simp only [GlobalTheory.KS.Square.rsT_sub]
    have hOi : O ≤ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j ⊓ V β) :=
      fun x hx => And.intro (And.intro (And.intro (hO hx).1.1.1 (hO hx).1.1.2.1) (hO hx).1.2)
        (And.intro (And.intro (hO hx).1.1.1 (hO hx).1.1.2.1) (hO hx).2)
    have hOi' : O ≤ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j' ⊓ V α) ⊓ (p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ p₂ ⁻¹ᵁ m ⁻¹ᵁ L.U j' ⊓ V β) :=
      fun x hx => And.intro (And.intro (And.intro (hO hx).1.1.1 (hO hx).1.1.2.2) (hO hx).1.2)
        (And.intro (And.intro (hO hx).1.1.1 (hO hx).1.1.2.2) (hO hx).2)
    rw [hR p₀ π₀ (fun α => α.1) sq₀ hs0 i j α β O hOi, hR p₁ π₁ (fun α => α.2.1) sq₁ hs1 i j α β O hOi,
      hR p₂ π₂ (fun α => α.2.2) sq₂ hs2 i j α β O hOi, hR p₀ π₀ (fun α => α.1) sq₀ hs0 i j' α β O hOi',
      hR p₁ π₁ (fun α => α.2.1) sq₁ hs1 i j' α β O hOi', hR p₂ π₂ (fun α => α.2.2) sq₂ hs2 i j' α β O hOi']
    have hOV : O ≤ V α ⊓ V β := fun x hx => And.intro (hO hx).1.2 (hO hx).2
    have hAα : O ≤ p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ V α := fun x hx => And.intro (hO hx).1.1.1 (hO hx).1.2
    have hAβ : O ≤ p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ V β := fun x hx => And.intro (hO hx).1.1.1 (hO hx).2
    have hCα : p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ V α ≤ p₁ ⁻¹ᵁ (m ⁻¹ᵁ L.U α.2.1 ⊓ m ⁻¹ᵁ L.U i) :=
      fun x hx => And.intro (hs1 α hx.2) hx.1
    have hCβ : p₁ ⁻¹ᵁ m ⁻¹ᵁ L.U i ⊓ V β ≤ p₁ ⁻¹ᵁ (m ⁻¹ᵁ L.U β.2.1 ⊓ m ⁻¹ᵁ L.U i) :=
      fun x hx => And.intro (hs1 β hx.2) hx.1
    simp only [GlobalTheory.KS.Square.rsT_pbT p₁ hAα hCα, GlobalTheory.KS.Square.rsT_pbT p₁ hAβ hCβ,
      GlobalTheory.KS.Square.rsT_rsT hAα inf_le_right, GlobalTheory.KS.Square.rsT_rsT hAβ inf_le_right]
    have hQ₀ : π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ (L.U j ⊓ L.U j') ≤ π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j :=
      fun x hx => And.intro hx.1 hx.2.1
    have hQ₀' : π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ (L.U j ⊓ L.U j') ≤ π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ L.U j' :=
      fun x hx => And.intro hx.1 hx.2.2
    have hT : m₂ ⁻¹ᵁ (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ (L.U j ⊓ L.U j')) ≤ p₂ ⁻¹ᵁ (m ⁻¹ᵁ L.U j ⊓ m ⁻¹ᵁ L.U j') := by
      intro x hx
      have h1 : x ∈ (m₂ ≫ π₂) ⁻¹ᵁ (L.U j ⊓ L.U j') := hx.2
      rw [sq₂] at h1
      exact h1
    have hOQ : O ≤ m₂ ⁻¹ᵁ (π₁ ⁻¹ᵁ L.U i ⊓ π₂ ⁻¹ᵁ (L.U j ⊓ L.U j')) := by
      intro x hx
      have h1 : x ∈ (p₁ ≫ m) ⁻¹ᵁ L.U i := (hO hx).1.1.1
      have h2 : x ∈ (p₂ ≫ m) ⁻¹ᵁ (L.U j ⊓ L.U j') := (hO hx).1.1.2
      rw [← sq₁] at h1
      rw [← sq₂] at h2
      exact And.intro h1 h2
    have E0 := dl_diff (hd₂ i j) (hd₂ i j') sq₀ hQ₀ hQ₀' (fun a => θ a j j') hT hw' (df' i j j') 1
      (fun a V h O hO => by rw [w₀' a V h O hO, Nat.cast_one, _root_.one_mul]) hφ α.1 β.1 hOQ
      (fun x hx => hs0 α (hO hx).1.2) (fun x hx => hs0 β (hO hx).2)
    have E1 := dl_diff (hd₂ i j) (hd₂ i j') sq₁ hQ₀ hQ₀' (fun a => θ a j j') hT hw' (df' i j j') 0
      (fun a V h O hO => by rw [w₁' a V h O hO, Nat.cast_zero, MulZeroClass.zero_mul]) hφ α.2.1 β.2.1 hOQ
      (fun x hx => hs1 α (hO hx).1.2) (fun x hx => hs1 β (hO hx).2)
    have E2 := dl_diff (hd₂ i j) (hd₂ i j') sq₂ hQ₀ hQ₀' (fun a => θ a j j') hT hw' (df' i j j') 1
      (fun a V h O hO => by rw [w₂' a V h O hO, Nat.cast_one, _root_.one_mul]) hφ α.2.2 β.2.2 hOQ
      (fun x hx => hs2 α (hO hx).1.2) (fun x hx => hs2 β (hO hx).2)
    have key : ∀ a, pbT p₂ (θ a j j') O * (pbT p₁ (φ a α.2.1 i) O - rsT (b a α) O - (pbT p₁ (φ a β.2.1 i) O - rsT (b a β) O)) =
        pbT p₂ (θ a j j') O * (((1 : ℕ) : Γ(Z, O)) * pbT p₀ (φ a α.1 β.1) O) -
        pbT p₂ (θ a j j') O * (((0 : ℕ) : Γ(Z, O)) * pbT p₁ (φ a α.2.1 β.2.1) O) -
        pbT p₂ (θ a j j') O * (((1 : ℕ) : Γ(Z, O)) * pbT p₂ (φ a α.2.2 β.2.2) O) := by
      intro a
      have c1 := pbT_coc (hc a) p₁ α.2.1 β.2.1 i (O := O) (fun x hx => hs1 α (hO hx).1.2)
        (fun x hx => hs1 β (hO hx).2) (fun x hx => (hO hx).1.1.1)
      have c2 := hB α β O hOV a
      push_cast
      linear_combination (-(pbT p₂ (θ a j j') O)) * (c1 + c2)
    rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linear_combination E0 - E1 - E2
end GlobalTheory.KS.Sym
