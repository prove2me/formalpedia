-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.HcptTie.drTie_of_hodgeCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:56:39.985314+00:00
-- url     : https://prove2.me/submissions/39379ae5-ac0f-4e5f-b2c6-07b31542c410

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_1a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibrePowerFreePullbackStatement
import Definitions.hex_6c.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowFnsOfAbelianGenericStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_89.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerLineBundleStatement
import Definitions.hex_b8.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_5f.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesUnramifiedPrimes
import Theorems.hex_ae.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_flag_congr
import Theorems.hex_e7.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_gr_congr
import Theorems.hex_7e.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_flag_cast
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_gr_cast
import Theorems.hex_c5.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_ind_cast
import Theorems.hex_4b.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_deg_one
import Theorems.hex_fa.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_deg_neg_one
import Theorems.hex_8a.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_natCast_residue_eq_zero
import Theorems.hex_9e.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_flag_basis
import Theorems.hex_bc.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Conj_HcptTie_eigLat_eq_V
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_45.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_LabelCount_labels_injective_card
import Theorems.hex_92.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Lat_IsFlagVBOn_isVBOn_gr_inter
import Theorems.hex_4b.hex_54.Thm_GlobalTheory_T_fibre_power_free_pullback
import Theorems.hex_8a.hex_17.Thm_GlobalTheory_T_hodge_cpt_interior_generic
import Theorems.hex_2f.hex_99.Thm_GlobalTheory_T_powFns_of_abelian_generic
import Theorems.hex_7a.hex_a8.Thm_GlobalTheory_T_regAt_noetherian_model_noetherian
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.HcptTie
namespace GlobalTheory.CompanionTheory.Ar.Conj.HcptTie
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) [Fintype (CMType H)] (M : GlobalTheory.CompanionTheory.Ar.Top.RootModel (CMType H) (D.p + D.q)) (𝔐 : HodgeCpt Y S M.y) (Fl : 𝔐.Flag) (e : CMType H × Fin (D.p + D.q) → M.Ω), Fl.RootLines M.xdeg e → ∀ p : ℕ, p.Prime → p ∉ S → ¬ (p : ℤ) ∣ NumberField.discr E → (∀ z : Y.X, (p : Y.X.residueField z) = 0 → FibPF Y.t z) → Nonempty (DRTie M D.p p H) := by
  intro E _ _ _ H D l Xo c Y S _ M 𝔐 Fl e hR p hp hS hd hfib
  obtain ⟨hint, -, -, hinj, -, -, -, hreg⟩ := GlobalTheory.T.hodge_cpt_interior_generic E H D l Xo c (𝓞 c.F) (algebraMap (𝓞 c.F) c.F) Y S M.Ω M.K M.ι
    M.y 𝔐 Subtype.val_injective
  have hcard := (LabelCount.labels_injective_card E H l c M.Ω 𝔐.cst).2
  have hnoeth := (GlobalTheory.T.regAt_noetherian_model_noetherian 𝔐.X M.Ω 𝔐.ξ ℤ ((k : M.K) → M.ι k) _ 𝔐.tie).2 𝔐.all
  haveI := hnoeth.1
  haveI := hnoeth.2
  have hpow : PowFns 𝔐.t := GlobalTheory.T.powFns_of_abelian_generic E H 𝔐.X 𝔐.t inferInstance inferInstance fun z hz => by
    have h1 : genPt 𝔐.ξ = z := hz _ (𝔐.all z)
    rw [← h1]
    exact hint
  have hc : ∀ τ : CMType H, D.p + D.q - D.p = labelRk D (.inr τ) := fun _ => Nat.add_sub_cancel_left _ _
  let G : (Σ s, Fin (labelRk D s)) → Lat 𝔐.ξ M.Ω := fun x => (𝔐.V x.1).gr (Fl.b x.1) x.2
  have hG : ∀ x, (G x).IsVBOn Set.univ 1 ⊤ := fun x =>
    (Lat.IsFlagVBOn.isVBOn_gr_inter 𝔐.X M.Ω 𝔐.ξ 𝔐.Li (𝔐.V x.1) Set.univ _ (Fl.b x.1) (flag_basis Fl x.1).1
      (Fl.sub x.1)).2.1 x.2
  have hroot : ∀ r, (Lat.tens (fun _ : Unit => G (HodgeCpt.rootIdx D r)) fun _ => HodgeCpt.rootSgn D r).IsDegOn Set.univ
      M.y (M.xdeg r) (e r) := hR
  have hV := fun (s : CMType H ⊕ CMType H) (q : Cpt 𝔐.ξ) (hq : InFibre 𝔐.ξ p q) =>
    eigLat_eq_V (𝔐 := 𝔐) s hp hS hq
  refine ⟨{
    X := 𝔐.X
    ξ := 𝔐.ξ
    tie := 𝔐.tie
    t := 𝔐.t
    pow := hpow
    fib := fun q hq => (GlobalTheory.T.fibre_power_free_pullback E H Y.X Y.t 𝔐.X 𝔐.t 𝔐.f 𝔐.m q.1).2 (hfib _ ?_)
    V := 𝔐.Li
    L := 𝔐.M
    r := 𝔐.ρ
    act := 𝔐.act
    σ := 𝔐.emb
    σ_inj := hinj
    card := ?_
    conj := fun _ _ => rfl
    reg := fun q _ s a => hreg s a q
    unram := hd
    b₁ := fun τ => Fl.b (.inl τ)
    b₂ := fun τ => Fl.b (.inr τ) ∘ Fin.cast (hc τ)
    ind₁ := fun τ => flag_basis Fl (.inl τ)
    ind₂ := fun τ => ind_cast (hc τ) (flag_basis Fl (.inr τ))
    flag₁ := fun τ => flag_congr (Set.subset_univ _) (fun q hq => hV _ q hq) (Fl.sub (.inl τ))
    flag₂ := fun τ => flag_cast (hc τ) (flag_congr (Set.subset_univ _) (fun q hq => hV _ q hq) (Fl.sub (.inr τ)))
    deg₁ := fun τ i h => ⟨e (τ, i), ?_⟩
    deg₂ := fun τ i h hj => ⟨(e (τ, i))⁻¹, ?_⟩ }⟩
  · have h0 := natCast_residue_eq_zero q hq
    have h1 : ((p : Y.X.residueField (𝔐.f q.1))) = 0 := by
      apply (𝔐.f.residueFieldMap q.1).hom.injective
      rw [map_natCast, map_zero]
      exact h0
    exact h1
  · rw [Fintype.card_sum] at hcard
    omega
  · have hidx : HodgeCpt.rootIdx D (τ, i) = ⟨.inl τ, ⟨i, h⟩⟩ := dif_pos h
    have hsgn : HodgeCpt.rootSgn D (τ, i) = 1 := if_pos h
    have h1 := hroot (τ, i)
    rw [hidx, hsgn] at h1
    exact deg_one (hG _) h1 fun q hq => gr_congr (hV _ q hq) _ _
  · have hn : ¬ (i : ℕ) < D.p := not_lt.2 hj
    have hidx : HodgeCpt.rootIdx D (τ, i) = ⟨.inr τ, ⟨D.p + D.q - 1 - i, by have := i.2; show _ < D.q; omega⟩⟩ := dif_neg hn
    have hsgn : HodgeCpt.rootSgn D (τ, i) = -1 := if_neg hn
    have h1 := hroot (τ, i)
    rw [hidx, hsgn] at h1
    rw [gr_cast]
    exact deg_neg_one (hG _) h1 fun q hq => gr_congr (hV _ q hq) _ _
end GlobalTheory.CompanionTheory.Ar.Conj.HcptTie
