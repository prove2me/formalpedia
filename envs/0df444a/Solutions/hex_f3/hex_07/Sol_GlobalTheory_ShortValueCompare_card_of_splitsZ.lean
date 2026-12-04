-- Prove2me | solution 1 for GlobalTheory.ShortValueCompare.card_of_splitsZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:05.091479+00:00
-- url     : https://prove2.me/submissions/9ce2def9-9ec2-4c33-97fa-7e01989417cd

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_9c.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_NormFactorThetaValue
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_0c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdmissibleFalseIffFirstInvariant
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsotropicGroupLatticeClassRepresentatives
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_ShortValueCompare_inZh_iff
import Theorems.hex_f1.hex_49.Thm_GlobalTheory_ShortValueCompare_exists_enum
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_ShortValueCompare_inZ_comp
import Theorems.hex_14.hex_26.Thm_GlobalTheory_ShortValueCompare_splitsZ_iff
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory GlobalTheory.ShortValueCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.GenusLatCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.ShortValueCompare
theorem _root_.solution {n N : ℕ} {Λ : Lat E n} (hs : Λ.SelfDual) (h : Λ.Admissible l.M N) {S : Type}
    [CommRing S] [Nontrivial S] {x0 : Sp S ⟶ Xo.X} {r : ℕ} {z : Fin r → Fin n → (ptO Xo x0 ⟶ Xo.univ.t.G)}
    (hz : SplitsZ Xo h x0 z) : r = (toGen Λ).zCard N (Dw.p + Dw.q) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let := Ideal.Quotient.field m
  let ψ : S →+* AlgebraicClosure (S ⧸ m) := (algebraMap (S ⧸ m) _).comp (Ideal.Quotient.mk m)
  obtain ⟨e, he1, he⟩ := exists_enum Xo (spMap ψ ≫ x0) hs h
  obtain ⟨h1, h2, h3⟩ := (splitsZ_iff Xo h x0 z).1 hz
  have hr : Set.range (fun i b => ptRes Xo x0 ψ ≫ z i b) = Set.range e := Set.ext fun a =>
    ⟨fun ⟨i, hi⟩ => (he a).1 (hi ▸ inZ_comp Xo h _ (hz.1 i)), fun ha => h3 _ ψ a ((inZh_iff Xo h a).2 ((he a).2 ha))⟩
  have := congrArg (fun s : Set _ => Nat.card s) hr
  rwa [Nat.card_range_of_injective (h2 _ ψ _ rfl), Nat.card_range_of_injective he1, Nat.card_fin, Nat.card_fin] at this
end GlobalTheory.ShortValueCompare
