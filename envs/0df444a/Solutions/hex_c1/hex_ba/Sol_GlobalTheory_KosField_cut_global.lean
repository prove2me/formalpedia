-- Prove2me | solution 1 for GlobalTheory.KosField.cut_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:01:46.233221+00:00
-- url     : https://prove2.me/submissions/48018bcc-4581-4841-b636-1dd70e136da7

import Mathlib
import Definitions.hex_25.hex_02.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemSpanOfForallGermMemSpan
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsMaximalOfFinitePrimes
import Definitions.hex_3a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulExactOfRegular
import Definitions.hex_d9.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CubeCutRegularSequence
import Definitions.hex_75.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RingKrullDimLocalizationQuotientLe
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAV
import Theorems.hex_2f.hex_0f.Thm_GlobalTheory_KosField_co_sub
import Theorems.hex_bf.hex_34.Thm_GlobalTheory_KosField_co_ofSec
import Theorems.hex_4e.hex_1f.Thm_GlobalTheory_KosField_co_sum
import Theorems.hex_83.hex_db.Thm_GlobalTheory_KosField_mulCube_comm
import Theorems.hex_cc.hex_0a.Thm_GlobalTheory_KosField_mem_mulCube_iff
import Theorems.hex_6a.hex_03.Thm_GlobalTheory_KosField_exists_sec_sum_of_ofSec_eq_sum
import Theorems.hex_6a.hex_00.Thm_GlobalTheory_KosField_gs_rs
import Theorems.hex_51.hex_09.Thm_P2M_GlobalTheory_KosField_gs_sub__a81f7d318d81
import Theorems.hex_1e.hex_67.Thm_GlobalTheory_KosField_gs_sum_mem
import Theorems.hex_3c.hex_15.Thm_GlobalTheory_KosField_sum_of_germs
import Theorems.hex_33.hex_ca.Thm_GlobalTheory_KosField_exists_interp
import Theorems.hex_a4.hex_5f.Thm_GlobalTheory_KosField_biInf_empty
import Theorems.hex_82.hex_ae.Thm_GlobalTheory_KosField_mem_biInf_of_forall
import Theorems.hex_74.hex_01.Thm_GlobalTheory_KosField_regular_cube
import Theorems.hex_8f.hex_f5.Thm_GlobalTheory_AbLaw_SecOn_ofSec_bijective
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_9e.hex_da.Thm_GlobalTheory_cube_cut_regular_sequence
import Theorems.hex_17.hex_f8.Thm_GlobalTheory_exists_finite_affine_refinement
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_05.hex_16.Thm_P2M_GlobalTheory_AmpleSpan_gs_sub__06afbcf890e6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.KosField
variable {X : Scheme.{0}} {L : LB X} {n l l' : ℤ} {V W : X.Opens}
variable {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) {κ : Type} (D : κ → X.Opens)
namespace GlobalTheory.KosField
theorem _root_.solution {K : Type} [Field K] (p : X ⟶ Sp K) [IsSeparated p] (hp : LocallyOfFiniteType p)
    [CompactSpace X] (hL : L.IsLB) {g : ℕ} (s : Fin g → LB.Sec (pw L n)) (hn : 0 < n)
    (hZ : Set.Finite {y : X | ∀ i, y ∉ Out.nonzeroLocus (s i)})
    (hreg : ∀ (V : X.Opens) (k : L.ι) (h : V ≤ L.U k), IsAffineOpen V →
      RingTheory.Sequence.IsWeaklyRegular Γ(X, V) (List.ofFn fun i => rs X h (sf (s i) k)))
    (hvan : ∀ (l : ℤ) (I : Type) [LinearOrder I] [Fintype I] (D : I → X.Opens), 1 ≤ l →
      (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → ∀ q, (cubeComplex (secCube p (pw L l) D)).ExactAt q)
    (c : X → L.ι) (hc : ∀ y, y ∈ L.U (c y)) :
    (∀ (i : Fin g) (l : ℤ) (y : LB.Sec (pw L l)) (ta : Fin g → LB.Sec (pw L l)), (i : ℕ) * n < l →
      (∀ k, sf (s i) k * sf y k =
        ∑ j ∈ Finset.univ.filter (fun j : Fin g => (j : ℕ) < i), sf (s j) k * sf (ta j) k) →
      ∀ d : ℤ, d = l - n → ∃ tb : Fin g → LB.Sec (pw L d), ∀ k, sf y k =
        ∑ j ∈ Finset.univ.filter (fun j : Fin g => (j : ℕ) < i), sf (s j) k * sf (tb j) k) ∧
    ∀ l : ℤ, g * n < l →
      (∀ a : ∀ y : X, X.presheaf.stalk y, ∃ sg : LB.Sec (pw L l), ∀ y, (∀ i, y ∉ Out.nonzeroLocus (s i)) →
        gs (𝟙 X) y (L.U (c y)) (sf sg (c y)) - a y ∈ zI s y (c y)) ∧
      ∀ sg : LB.Sec (pw L l), (∀ y, (∀ i, y ∉ Out.nonzeroLocus (s i)) →
        gs (𝟙 X) y (L.U (c y)) (sf sg (c y)) ∈ zI s y (c y)) →
        ∀ d : ℤ, d = l - n → ∃ ta : Fin g → LB.Sec (pw L d), ∀ k, sf sg k = ∑ j, sf (s j) k * sf (ta j) k := by
  classical
  obtain ⟨I, _, D, kk, hD, hle, hcov⟩ := exists_finite_affine_refinement hL
  letI : LinearOrder I := linearOrderOfSTO WellOrderingRel
  haveI : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from p]
    infer_instance
  have haff : ∀ T : Finset I, T.Nonempty → IsAffineOpen (⨅ i ∈ T, D i) := fun T hT =>
    IsAffineOpen.biInf _ (Finset.finite_toSet _) (by exact_mod_cast hT) fun i _ => hD i
  have hin : ∀ (T : Finset I) a, a ∈ T → ⨅ i ∈ T, D i ≤ L.U (kk a) := fun T a ha =>
    (biInf_le _ ha).trans (hle a)
  have htop : ⨆ i, D i = ⊤ := top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.2 (hcov y)
  obtain ⟨H1, H2⟩ := GlobalTheory.cube_cut_regular_sequence K I g n (fun l => secCube p (pw L l) D)
    (fun i => mulCube p D (s i)) hn (fun i j => mulCube_comm p D (s i) (s j))
    (fun T hT i l l' y e hy => by
      obtain ⟨a, ha⟩ := hT
      exact regular_cube p D hL s T (kk a) (hin T a ha) (hreg _ _ _ (haff T ⟨a, ha⟩)) i l l' y e hy)
    (fun l hl => hvan l I D hl hD htop)
  refine ⟨fun i l y ta hi e d hd => ?_, fun l hl => ⟨fun a => ?_, fun sg hsg d hd => ?_⟩⟩
  · subst hd
    refine exists_sec_sum_of_ofSec_eq_sum (biInf_empty D) _ s (sub_add_cancel l n).symm y
      ((mem_mulCube_iff p D (fun j : Fin g => (j : ℕ) < i) s ∅ _).1
        (H1 i l (l + n) (GlobalTheory.LB.ofSec y _ : SecOn (pw L l) _) rfl hi
          ((mem_mulCube_iff p D (fun j : Fin g => (j : ℕ) < i) s ∅
            (mulPw (s i) l (l + n) _ (GlobalTheory.LB.ofSec y _))).2 ⟨fun j => GlobalTheory.LB.ofSec (ta j) _, co_ext fun k => ?_⟩)))
    simp only [co_sum, co_mulPw _ rfl, co_ofSec, ← map_mul, ← map_sum, e k]
  · choose σ hσ using fun b : I => exists_interp p hp hL (haff {b} (by simp)) (hin {b} b (by simp)) s hZ c hc a l
    obtain ⟨y₀, hy₀⟩ := (H2 l hl).2 σ fun b b' => by
      have h1 := iInf_le_iInf_of_subset D (show ({b} : Finset I) ⊆ {b, b'} by simp)
      have h2 := iInf_le_iInf_of_subset D (show ({b'} : Finset I) ⊆ {b, b'} by simp)
      refine (mem_mulCube_iff p D (fun j : Fin g => (j : ℕ) < g) s {b, b'}
        (SecOn.restrict _ h1 (σ b) - SecOn.restrict _ h2 (σ b'))).2
        (sum_of_germs hL (haff _ (by simp)) (hin _ b (by simp)) s (sub_add_cancel l n).symm c hc _
          fun y hy hz => ?_)
      have hO : y ∈ (⨅ i ∈ ({b, b'} : Finset I), D i) ⊓ L.U (c y) := ⟨hy, hc y⟩
      rw [co_sub, co_restrict, co_restrict, gs_sub' y hO, gs_rs y _ hO, gs_rs y _ hO]
      have := Ideal.sub_mem _ (hσ b y (h1 hy) hz) (hσ b' y (h2 hy) hz)
      rwa [sub_sub_sub_cancel_right] at this
    obtain ⟨sg, rfl⟩ := (SecOn.ofSec_bijective (M := pw L l) (biInf_empty D)).2 y₀
    refine ⟨sg, fun y hz => ?_⟩
    obtain ⟨b, hb⟩ := hcov y
    have hy : y ∈ ⨅ i ∈ ({b} : Finset I), D i := mem_biInf_of_forall D _ y (by simpa using hb)
    have hO : y ∈ (⨅ i ∈ ({b} : Finset I), D i) ⊓ L.U (c y) := ⟨hy, hc y⟩
    obtain ⟨t, ht⟩ := (mem_mulCube_iff p D (fun j : Fin g => (j : ℕ) < g) s {b}
      (SecOn.restrict _ (iInf_le_iInf_of_subset D (Finset.empty_subset {b})) (GlobalTheory.LB.ofSec sg _) - σ b)).1 (hy₀ b)
    have h1 := gs_sum_mem (Finset.univ.filter (fun j : Fin g => (j : ℕ) < g)) s (sub_add_cancel l n).symm t y hy (hc y)
    rw [← ht, SecOn.restrict_ofSec, co_sub, co_ofSec, gs_sub' y hO, gs_rs y _ hO] at h1
    have := Ideal.add_mem _ h1 (hσ b y hy hz)
    rwa [sub_add_sub_cancel] at this
  · subst hd
    have := exists_sec_sum_of_ofSec_eq_sum (biInf_empty D) _ s (sub_add_cancel l n).symm sg
      ((mem_mulCube_iff p D (fun j : Fin g => (j : ℕ) < g) s ∅ _).1
        ((H2 l hl).1 (GlobalTheory.LB.ofSec sg _ : SecOn (pw L l) _) fun b => by
          refine (mem_mulCube_iff p D (fun j : Fin g => (j : ℕ) < g) s {b}
            (SecOn.restrict _ (iInf_le_iInf_of_subset D (Finset.empty_subset {b})) (GlobalTheory.LB.ofSec sg _))).2
            (sum_of_germs hL (haff _ (by simp)) (hin _ b (by simp)) s (sub_add_cancel l n).symm c hc _
              fun y hy hz => ?_)
          have hO : y ∈ (⨅ i ∈ ({b} : Finset I), D i) ⊓ L.U (c y) := ⟨hy, hc y⟩
          rw [SecOn.restrict_ofSec, co_ofSec, gs_rs y _ hO]
          exact hsg y hz))
    rwa [Finset.filter_true_of_mem (fun j _ => j.2)] at this
end GlobalTheory.KosField
