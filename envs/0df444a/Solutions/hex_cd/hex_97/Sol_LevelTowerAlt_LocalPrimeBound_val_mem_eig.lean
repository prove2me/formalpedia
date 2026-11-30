-- Prove2me | solution 1 for LevelTowerAlt.LocalPrimeBound.val_mem_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:23:24.812337+00:00
-- url     : https://prove2.me/submissions/d8a0e244-4950-4fbb-81be-e178dc48bf99

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_3c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompat
import Definitions.hex_75.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBound
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_cd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeStableUnderAction
import Definitions.hex_62.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundleStatement
import Definitions.hex_d0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbeddingInjectiveStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_a2.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SandwichPointOverFieldExtStatement
import Definitions.hex_27.hex_31.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelGeo
import Definitions.hex_a7.hex_ab.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalCyclotomic
import Theorems.hex_ad.hex_62.Thm_LevelTowerAlt_LocalPrimeBound_mem_eigSp
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_b1.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_val_smul
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LieFib_valAt_base
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_02.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_base
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_48.hex_69.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_smul
import Theorems.hex_92.hex_bc.Thm_PositivityTheory_HtPt_Gh_valAt_act
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option backward.isDefEq.respectTransparency false
noncomputable section
open LevelTowerAlt LevelTowerAlt.LocalPrimeBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  (𝔐 : HodgeCpt Y S y) {R : Type} [CommRing R] [IsLocalRing R] (z : Sp R ⟶ 𝔐.X)
variable {C : Type} [Field C] [CharZero C] [Algebra R C] {EC : Type} [AddCommGroup EC] [Module C EC] [Module R EC]
  [IsScalarTower R C EC] (MC : LieModel 𝔐.t.G (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ z) EC)
  (ρC : 𝓞 E →+* Module.End C EC) (hact : MC.IsActOf 𝔐.t.act.act ρC)
include hact
omit [∀ k, Fintype (J k)] [CharZero C] [Module R EC] [IsScalarTower R C EC]
namespace LevelTowerAlt.LocalPrimeBound
theorem _root_.solution {s : CMType H ⊕ CMType H} {σ : 𝓞 E →+* R} (hσ : ∀ a, ValAt 𝔐.ξ z (𝔐.emb s a) (σ a))
    {e : 𝔐.Li} {x : EC} (he : e ∈ 𝔐.Vgen s)
    (hx : 𝔐.M.ValAt (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ z) e (MC.pt x)) :
    x ∈ eigSp ρC ((algebraMap R C).comp σ) := by
  refine mem_eigSp.2 fun a => ?_
  haveI := 𝔐.t.act.hom a
  have h1 := PositivityTheory.HtPt.Gh.valAt_act 𝔐.M MC _ _ _ (𝔐.act a) (hact a) hx
  have h2 := PtHt.FinFrame.val_smul (LieTangent.valAt_base 𝔐.tie.gen (algebraMap R C) (hσ a)) hx
  rw [mem_eigSp.1 he a] at h1
  exact MC.inj (h1.unique 𝔐.tie.gen h2)
end LevelTowerAlt.LocalPrimeBound
