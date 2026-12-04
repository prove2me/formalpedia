-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramFrame.lattices_off_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:14:24.314327+00:00
-- url     : https://prove2.me/submissions/97114192-a1fe-4176-9499-e1ca238fc501

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_19.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarised
import Definitions.hex_61.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPoint
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
import Definitions.hex_28.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCompactificationInteriorPoint
import Theorems.hex_90.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_labelEmb_injective
import Theorems.hex_af.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_labelHom_bijective
import Theorems.hex_f3.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_mem_regAt_of_isIntegral
import Theorems.hex_c8.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_inv_mem_regAt
import Theorems.hex_80.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_lat_stable
import Theorems.hex_8c.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_mem_of_sum_mem
import Theorems.hex_28.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_unitAt_natCast
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_of_not
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1a.hex_8b.Thm_GlobalTheory_T_eigenspace_decomposition_internal
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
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
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
open Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramFrame
theorem _root_.solution (𝔐 : HodgeCpt Y S y) (q : Cpt 𝔐.ξ) (hq : ∀ r : ℕ, r.Prime → ¬ InFibre 𝔐.ξ r q) :
    iSupIndep 𝔐.Vgen ∧ (∀ s, 𝔐.V s q = 𝔐.dR s q) ∧ 𝔐.M.lat q = ⨆ s, 𝔐.dR s q := by
  classical
  have hcst : Function.Injective 𝔐.cst := 𝔐.cst.injective
  haveI hchar : CharZero Ω := charZero_of_injective_ringHom hcst
  have hinj : Function.Injective 𝔐.emb := by
    intro s s' h
    refine HodgeBasic.labelEmb_injective c (RingHom.ext fun a => hcst ?_)
    exact congrArg (fun m : 𝓞 E →+* Ω => m a) h
  letI : Fintype (CMType H) := Fintype.ofFinite _
  have hcard : Fintype.card (CMType H ⊕ CMType H) = Module.finrank ℚ E := by
    rw [Fintype.card_of_bijective (HodgeBasic.labelHom_bijective H), Embeddings.card]
  have hint := GlobalTheory.T.eigenspace_decomposition_internal Ω 𝔐.Li E 𝔐.ρ (CMType H ⊕ CMType H) 𝔐.emb hinj hcard
  have htop := hint.submodule_iSup_eq_top
  have hreg : ∀ s a, 𝔐.emb s a ∈ regAt 𝔐.ξ q := fun s a =>
    HodgeBasic.mem_regAt_of_isIntegral 𝔐.tie.gen 𝔐.all 𝔐.normal q
      ((Algebra.IsIntegral.isIntegral (R := ℤ) a).map (𝔐.emb s).toIntAlgHom)
  have hnat := HodgeChar0.unitAt_natCast (q := q) hq
  have hV : ∀ s, 𝔐.V s q = 𝔐.dR s q := fun s =>
    Lat.patch_of_not S _ _ fun p hp => hq p (𝔐.S_prime p hp)
  have hintg : ∀ (s : CMType H ⊕ CMType H) a, _root_.IsIntegral ℤ (𝔐.emb s a) := fun s a =>
    (Algebra.IsIntegral.isIntegral (R := ℤ) a).map (𝔐.emb s).toIntAlgHom
  have hsep : ∀ s t, s ≠ t → ∃ a, 𝔐.emb s a ≠ 𝔐.emb t a ∧ (𝔐.emb s a - 𝔐.emb t a)⁻¹ ∈ regAt 𝔐.ξ q := by
    intro s t hst
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 (fun e => hst (hinj e))
    exact ⟨a, ha, HodgeChar0.inv_mem_regAt hnat (sub_mem (hreg s a) (hreg t a)) ((hintg s a).sub (hintg t a))⟩
  refine ⟨hint.submodule_iSupIndep, hV, le_antisymm (fun e he => ?_) (iSup_le fun s => inf_le_left)⟩
  have he' : e ∈ ⨆ s, 𝔐.Vgen s := by rw [show (⨆ s, 𝔐.Vgen s) = ⊤ from htop]; trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 he'
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at he ⊢
  have h1 := HodgeChar0.mem_of_sum_mem (𝔐.M.lat q) 𝔐.ρ 𝔐.emb
    (fun a e he => HodgeChar0.lat_stable 𝔐.M 𝔐.t.act 𝔐.ρ 𝔐.act q a he) hreg hsep Finset.univ f
    (fun s _ => hf s) he
  exact Submodule.sum_mem _ fun s _ =>
    Submodule.mem_iSup_of_mem s ⟨h1 s (Finset.mem_univ s), hf s⟩
end GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramFrame
