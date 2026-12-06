-- Prove2me | solution 1 for LevelTowerAlt.Gram.exists_gram
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T19:38:55.61867+00:00
-- url     : https://prove2.me/submissions/5a7f699d-a577-4bb9-ae16-d081d725d43e

import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_6d.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeFormOfIsHodgeGram
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramPullbackIff
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_04.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogenyStatement
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b3.hex_f5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsGram
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_b2.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_exists_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open MonoidalCategory CartesianMonoidalCategory MonObj
open LevelTowerAlt LevelTowerAlt.Gram
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (t : SAB H S), IsProper t.G.hom → Out.RelAmple t.G t.PP.L → Out.KTriv t.G t.PP.L → ∀ (x : Sp ℂ ⟶ S) (n : ℕ) (v : Fin n → (epsAt x ⟶ t.G)), (∀ i, IsTanAt t.G x (v i)) → ∃ Γ : Matrix (Fin n) (Fin n) ℂ, IsHodgeGram t.G t.PP.L x v Γ := by
  first
  | exact (fun E Field E NumberField E IsCMField E H S t => (fun hh1 => (fun hh2 => (fun hh3 => (fun x n v => (fun hh4 => ((((((GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.exists_gram _ _ _ _ _ _ _ _ _ t) hh1) hh2) hh3) x n v) (fun i => (hh4 i)))))))))
  | (intros; exact (fun E Field E NumberField E IsCMField E H S t => (fun hh1 => (fun hh2 => (fun hh3 => (fun x n v => (fun hh4 => ((((((GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.exists_gram _ _ _ _ _ _ _ _ _ t) hh1) hh2) hh3) x n v) (fun i => (hh4 i))))))))))
  | (apply GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.exists_gram <;> first | assumption | infer_instance)
