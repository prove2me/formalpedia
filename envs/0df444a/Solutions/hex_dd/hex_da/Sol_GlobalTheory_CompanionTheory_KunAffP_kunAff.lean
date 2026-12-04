-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunAffP.kunAff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:22:41.091009+00:00
-- url     : https://prove2.me/submissions/19e8d465-274b-4022-abeb-9b75099684bb

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
import Theorems.hex_4f.hex_9d.Thm_GlobalTheory_CompanionTheory_KunAffP_glue_abs
import Theorems.hex_db.hex_19.Thm_GlobalTheory_CompanionTheory_KunAffP_bilin_ext
import Theorems.hex_86.hex_11.Thm_GlobalTheory_CompanionTheory_KunAffP_tensor_etale
import Theorems.hex_eb.hex_77.Thm_GlobalTheory_CompanionTheory_KunAffP_cup_pull_cls
import Theorems.hex_b2.hex_0c.Thm_GlobalTheory_CompanionTheory_KunAffP_gen2
import Theorems.hex_b9.hex_22.Thm_GlobalTheory_CompanionTheory_KunAffP_prod_affine
import Theorems.hex_5f.hex_f7.Thm_GlobalTheory_CompanionTheory_KunAffP_prod_bij
import Theorems.hex_6e.hex_c7.Thm_GlobalTheory_CompanionTheory_KunAffP_form_tensor
import Theorems.hex_ab.hex_54.Thm_CrystallineSemistableComparison_P_cup_bilin
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_2e.hex_2b.Thm_GlobalTheory_Retract_etale
import Theorems.hex_59.hex_08.Thm_GlobalTheory_Serre_IsTensor_etale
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
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
set_option maxHeartbeats 2000000
namespace GlobalTheory.CompanionTheory.KunAffP
theorem _root_.solution (hU : FormUniq) (hS : SiteLaws) (hA : AffOm) (hN : OmNat) (hL : FormLaws) (hC : FormCup) (hK : OmKun) : KunAff := by
  intro K _ _ X X' P q q' p₁ p₂ hP V V' d d' ⟨cV⟩ ⟨cV'⟩
  have haff := prod_affine q q' p₁ p₂ hP V V' cV.affine cV'.affine
  let ψ := AlgEquiv.ofBijective _ (prod_bij q q' p₁ p₂ hP V V' cV.affine cV'.affine)
  have cP : Coord (p₁ ≫ q) (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V') (d + d') :=
    ⟨haff, _, tensor_etale ψ (A := Sec q V) (B := Sec q' V') (C := Sec (p₁ ≫ q) (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V')) cV.t cV'.t cV.etale cV'.etale⟩
  refine ⟨⟨cP⟩, fun c h h' => ?_⟩
  choose eA iA bA using fun a => (hA K X q V d ⟨cV⟩ a).2
  choose eB iB bB using fun a => (hA K X' q' V' d' ⟨cV'⟩ a).2
  choose eP iP bP using fun a => (hA K P (p₁ ≫ q) _ _ ⟨cP⟩ a).2
  obtain ⟨ek, hek⟩ := hK K (Sec q V) (Sec q' V') c
  obtain ⟨E, hE⟩ : ∃ E : (∀ a : Fin (c + 1), TensorProduct K (Om K (Sec q V) a) (Om K (Sec q' V') (c - a))) ≃ₗ[K]
      HV (p₁ ≫ q) (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V') c c, ∀ m, E m = eP c (omMap ψ.toAlgHom c (ek m)) :=
    ⟨ek ≪≫ₗ omEquiv hL ψ c ≪≫ₗ LinearEquiv.ofBijective (eP c) (bP c), fun m => rfl⟩
  obtain ⟨e, he⟩ := glue_abs (K := K) (c := c) (fun a : Fin (c + 1) => LinearEquiv.ofBijective (eA a) (bA a))
    (fun a => LinearEquiv.ofBijective (eB (c - a)) (bB (c - a))) E
  refine ⟨e, fun a hc x y hx hy hz => ?_⟩
  obtain ⟨b, hb⟩ := CrystallineSemistableComparison.P.cup_bilin (pairU (p₁ ≫ q) (inU (p₁ ≫ q) (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V')) hc) hc
  let m₁ : HV q V a a →ₗ[K] HV (p₁ ≫ q) (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V') a a := (morV p₁ rfl a h).pull a
  let m₂ : HV q' V' (c - a) (c - a) →ₗ[K] HV (p₁ ≫ q) (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V') (c - a) (c - a) :=
    (morV p₂ hP.w.symm (c - a) h').pull (c - a)
  have key : (TensorProduct.mk K _ _).compr₂ (e.toLinearMap ∘ₗ LinearMap.single K (fun i : Fin (c + 1) => TensorProduct K (HV q V i i) (HV q' V' (c - i) (c - i))) a) = b.compl₁₂ m₁ m₂ := by
    refine bilin_ext (eA a) (eB (c - a)) (bA a).2 (bB (c - a)).2 {ω | ∃ g₀ g, ω = form K g₀ g} {ω | ∃ g₀ g, ω = form K g₀ g}
      (hL K (Sec q V) (Sec q V) a).1 (hL K (Sec q' V') (Sec q' V') (c - a)).1 _ _ ?_
    rintro _ ⟨g₀, g, rfl⟩ _ ⟨k₀, k, rfl⟩
    have hg := gen2 hU hN hL hC q q' p₁ p₂ hP.w.symm V V' _ inf_le_left inf_le_right h h' hc (eA a) (eB (c - a)) (eP a)
      (eP (c - a)) (eP c) (iA a) (iB _) (iP a) (iP _) (iP c) g₀ g k₀ k
    change e (Pi.single a (eA a (form K g₀ g) ⊗ₜ eB (c - a) (form K k₀ k))) = b (m₁ _) (m₂ _)
    rw [hb]
    refine Eq.trans ?_ hg.symm
    refine (he a (form K g₀ g) (form K k₀ k)).trans ((hE _).trans ?_)
    refine congrArg (eP c) ?_
    refine (congrArg (omMap ψ.toAlgHom c) (hek a g₀ g k₀ k)).trans ?_
    exact form_tensor hL ψ _ _ (fun x y => rfl) _ g₀ g k₀ k
  have key' := LinearMap.congr_fun (LinearMap.congr_fun key ((CH.cx _).cls x hx)) ((CH.cx _).cls y hy)
  refine Eq.trans key' ?_
  change b (m₁ _) (m₂ _) = _
  rw [hb]
  exact cup_pull_cls q q' p₁ p₂ hP.w.symm V V' _ h h' hc x y hx hy hz
end GlobalTheory.CompanionTheory.KunAffP
