-- Prove2me | solution 1 for GlobalTheory.FibreFrame.exists_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:59:43.833129+00:00
-- url     : https://prove2.me/submissions/525fb14b-e6bb-41cc-ac4a-feed806a5109

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisFSum
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffMemSubfield
import Definitions.hex_54.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RepTransport
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_61.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibres
import Theorems.hex_67.hex_62.Thm_GlobalTheory_FibreFrame_fib_snd
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_b0.hex_a8.Thm_GlobalTheory_FibreFrame_rep_self
import Theorems.hex_cf.hex_4c.Thm_GlobalTheory_FibreFrame_Rep_hasVal
import Theorems.hex_ff.hex_38.Thm_GlobalTheory_FibreFrame_mem_of_inverse
import Theorems.hex_98.hex_8f.Thm_GlobalTheory_FibreFrame_hasVal_unique
import Theorems.hex_c6.hex_3b.Thm_GlobalTheory_FibreFrame_rep_of_hasVal
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_AnArc_exists_basis_FSum
import Theorems.hex_2a.hex_f5.Thm_GlobalTheory_ArcPts_exists_isComb_halfRing
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_Conv_mem_convLaurent_iff_halfRing
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibreFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {y : Sp ℂ⸨X⸩ ⟶ S} (Φ : GenPts A t y) {j : ℕ} [NeZero j]
namespace GlobalTheory.FibreFrame
theorem _root_.solution (hA : AnFin A) {N : ℕ} {β : Fin N → SecP t.PP.L (pullback.fst t.G.hom y) j}
    (hβ : ∀ s, ∃! c, Rep (pullback.snd t.G.hom y) β s c)
    (hK : ∀ i v a, HasVal (β i) (fib (Φ.x v)) (Φ.τ v) a → a ∈ Conv.convLaurent) :
    ∃ (T : ℝ) (a : A.X → ((Fin A.gB → ℂ) → ℂ) → Fin N → Conv.halfRing T),
      (∀ α, ∀ th ∈ A.Theta j α, Rep (pullback.snd t.G.hom y) β (Φ.sig j α th) fun i => a α th i) ∧
      ∃ (n : ℕ) (α : Fin n → A.X) (th : Fin n → (Fin A.gB → ℂ) → ℂ) (g : Fin N → Fin n → Conv.halfRing T),
        (∀ k, th k ∈ A.Theta j (α k)) ∧ ∀ i l, ∑ k, g i k * a (α k) (th k) l = (Pi.single i 1 : Fin N → _) l := by
  classical
  obtain ⟨n, α, th, -, hth, hli, -, hsp⟩ := GlobalTheory.AnArc.exists_basis_FSum _ A hA j
  choose a ha _ using fun α th => hβ (Φ.sig j α th)
  have hv := fun k => Φ.val j (α k) (th k) (hth k)
  have h1 : ∀ i, ∃ g : Fin n → ℂ⸨X⸩, (∀ k, g k ∈ Conv.convLaurent) ∧
      ∀ v, HasVal (β i) (fib (Φ.x v)) (Φ.τ v) (∑ k, g k * A.FSum j (α k) (th k) v) := fun i => by
    obtain ⟨f, hf, hfv⟩ := Φ.span j (β i)
    obtain ⟨T, ⟨n', r, α', th', h1, h2⟩, -⟩ := GlobalTheory.ArcPts.exists_isComb_halfRing _ A hA j f hf fun v => hK i v _ (hfv v)
    choose r' hr' e using fun k => hsp (α' k) (th' k) (h1 k).2
    refine ⟨fun k => ∑ k', r k' * r' k' k, fun k => Conv.halfRing_le_convLaurent T
      (sum_mem fun k' _ => mul_mem (h1 k').1 (hr' k' k T)), fun v => ?_⟩
    have e' : ∑ k, (∑ k', r k' * r' k' k) * A.FSum j (α k) (th k) v = f v := by
      rw [h2 v]
      simp only [e, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
      exact Finset.sum_comm
    rw [e']
    exact hfv v
  choose g hg hgv using h1
  have h₂ : ∀ i l, ∑ k, g i k * a (α k) (th k) l = (Pi.single i 1 : Fin N → _) l := fun i =>
    congrFun ((hβ (β i)).unique ((rep_of_hasVal Φ hv (hgv i)).trans fun k => ha _ _) (rep_self _ _ i))
  have h₁ : ∀ k b, ∑ i, a (α k) (th k) i * g i b = (Pi.single k 1 : Fin n → _) b := fun k => by
    refine Fintype.linearIndependent_iffₛ.1 hli _ _ (funext fun v => ?_)
    have := hasVal_unique Φ ((ha (α k) (th k)).hasVal (fib_snd _) fun i => hgv i v) (hv k v)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, _root_.one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← this]
    simp only [Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
    exact Finset.sum_comm
  choose Tg hTg using fun i k => Conv.mem_convLaurent_iff_halfRing.1 (hg i k)
  choose Tc hTc using fun k l => Conv.mem_convLaurent_iff_halfRing.1 (mem_of_inverse _ hg h₁ h₂ k l)
  obtain ⟨T₁, hT₁⟩ := (Set.finite_range fun p : Fin N × Fin n => Tg p.1 p.2).bddAbove
  obtain ⟨T₂, hT₂⟩ := (Set.finite_range fun p : Fin N × Fin n => Tc p.2 p.1).bddAbove
  have hgT : ∀ i k, g i k ∈ Conv.halfRing (max T₁ T₂) := fun i k =>
    Conv.halfRing_mono ((hT₁ ⟨(i, k), rfl⟩).trans (le_max_left _ _)) (hTg i k)
  have haT : ∀ α', ∀ th' ∈ A.Theta j α', ∀ l, a α' th' l ∈ Conv.halfRing (max T₁ T₂) := fun α' th' h' l => by
    obtain ⟨r, hr, e⟩ := hsp α' th' h'
    rw [(hβ _).unique (ha α' th') ((rep_of_hasVal Φ hv fun v => e v ▸ Φ.val j α' th' h' v).trans fun k => ha _ _)]
    exact sum_mem fun k _ => mul_mem (hr k _)
      (Conv.halfRing_mono ((hT₂ ⟨(l, k), rfl⟩).trans (le_max_right _ _)) (hTc k l))
  refine ⟨max T₁ T₂, fun α' th' l => if h : th' ∈ A.Theta j α' then ⟨_, haT α' th' h l⟩ else 0,
    fun α' th' h => by simpa only [dif_pos h] using ha α' th', n, α, th, fun i k => ⟨_, hgT i k⟩, hth, fun i l => ?_⟩
  apply Subtype.ext
  simp only [dif_pos (hth _)]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine (h₂ i l).trans ?_
  by_cases h : l = i
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]
end GlobalTheory.FibreFrame
