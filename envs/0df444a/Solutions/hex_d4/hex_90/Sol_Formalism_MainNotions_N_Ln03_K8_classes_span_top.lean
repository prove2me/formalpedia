-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.K8.classes_span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:09:49.832102+00:00
-- url     : https://prove2.me/submissions/a5a05f3a-a09a-48db-a629-23ef6a419a89

import Definitions.hex_2b.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_LevBMemFil
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_KerEqOfSpan
import Definitions.hex_a3.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GradedClassDecomposition
import Theorems.hex_21.hex_3b.Thm_Formalism_MainNotions_N_Ln03_K8_graded_class_decomposition
import Theorems.hex_e4.hex_3f.Thm_Formalism_MainNotions_N_Ln03_K8_levB_mem_fil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
    {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n}
namespace Formalism.MainNotions.N.Ln03.K8
theorem _root_.solution (hP4 : LevelMapHodgeFiltration W) (hcrys : IsCrys PD T.ρ)
    (hLb : ∀ (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
      W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (Lb.levB T i ζ x k))
    (s : ℕ) (hfilt : IsFilt (FilD W T c s)) (ζ : Rs LL PD.p s) :
    Submodule.span LL (Set.range (classAtRoot c hP4 hcrys hLb s ζ)) = ⊤ := by
  set F := FilD W T c s with hFdef
  set U := Submodule.span LL (Set.range (classAtRoot c hP4 hcrys hLb s ζ)) with hU
  obtain ⟨hanti, ⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := hfilt
  have hprim : IsPrimitiveRoot (ζ : LL) (PD.p ^ (s + 1)) :=
    (mem_primitiveRoots (pow_pos PD.hp.pos _)).1 ζ.2
  have htop : ∀ j : ℤ, 1 - lo ≤ j → F (1 - j) = ⊤ := by
    intro j hj
    exact eq_top_iff.2 (hlo ▸ hanti (by omega))
  have hbot : ∀ j : ℤ, j < -hi → F (-j) = ⊥ := by
    intro j hj
    exact eq_bot_iff.2 (hhi ▸ hanti (by omega))

  have hsingle : ∀ (m : ℕ) (k : ℤ), (1 - lo - k).toNat = m → ∀ (w : Dc W T c) (hw : w ∈ F (-k)),
      singleCoeffClass F k w hw ∈ U := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro k hk w hw
    by_cases hK : 1 - lo ≤ k
    · have h0 : singleCoeffClass F k w hw = 0 := by
        unfold singleCoeffClass
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_pi]
        intro j _
        show (Pi.single k w : ℤ → Dc W T c) j ∈ F (1 - j)
        by_cases hj : j = k
        · subst hj
          rw [htop j hK]
          exact Submodule.mem_top
        · rw [Pi.single_eq_of_ne hj]
          exact zero_mem _
      rw [h0]
      exact zero_mem _
    · rw [not_le] at hK
      obtain ⟨x, a, ha0, hlow, hk0⟩ := (hP4 T hcrys c s ζ hprim).2 k
        (ιV PD (LL := LL) (V := T.V) (w : T.V ⊗[Qp] B)) hw
      let gx : ↥(Submodule.pi Set.univ fun k : ℤ => F (-k)) :=
        ⟨fun k => (⟨Lb.levB T c ζ x k, Lb.mem T c ζ x k⟩ : Dc W T c),
          fun k _ => levB_mem_fil hP4 hcrys hLb s ζ x k⟩
      let h := a • gx - singleCoeffElement F k w hw
      have hcls : (Submodule.Quotient.mk h : GrQ F) =
          a • classAtRoot c hP4 hcrys hLb s ζ x - singleCoeffClass F k w hw := by
        rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
        rfl
      have hval : ∀ j, ((h : ℤ → Dc W T c) j : T.V ⊗[Qp] B) =
          a • Lb.levB T c ζ x j - ((Pi.single k w : ℤ → Dc W T c) j : T.V ⊗[Qp] B) := by
        intro j
        rfl
      have hlowh : ∀ j < k + 1, (h : ℤ → Dc W T c) j ∈ F (1 - j) := by
        intro j hj
        show ιV PD (LL := LL) (V := T.V) (((h : ℤ → Dc W T c) j : T.V ⊗[Qp] B)) ∈ FilLev W T c s (1 - j)
        rw [hval, map_sub, map_smul, ← hLb]
        by_cases hjk : j = k
        · subst hjk
          rw [Pi.single_eq_same, ← neg_add_eq_sub]
          exact hk0
        · rw [Pi.single_eq_of_ne hjk, ZeroMemClass.coe_zero, map_zero, sub_zero, ← neg_add_eq_sub]
          exact hlow j (by omega)
      have hhigh : ∀ j ≥ 1 - lo, (h : ℤ → Dc W T c) j ∈ F (1 - j) := by
        intro j hj
        rw [htop j hj]
        exact Submodule.mem_top
      have hdec := graded_class_decomposition F h (k + 1) (1 - lo) hlowh hhigh
      have hsk : singleCoeffClass F k w hw = a • classAtRoot c hP4 hcrys hLb s ζ x -
          Submodule.Quotient.mk h := by
        rw [hcls]
        abel
      rw [hsk]
      refine sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)) ?_
      rw [hdec]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact ih (1 - lo - j).toNat (by omega) j rfl _ _
  rw [eq_top_iff]
  intro q _
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hlow' : ∀ j < -hi, (g : ℤ → Dc W T c) j ∈ F (1 - j) := by
    intro j hj
    have h0 : (g : ℤ → Dc W T c) j ∈ F (-j) := Submodule.mem_pi.1 g.2 j (Set.mem_univ j)
    rw [hbot j hj, Submodule.mem_bot] at h0
    rw [h0]
    exact zero_mem _
  have hhigh' : ∀ j ≥ 1 - lo, (g : ℤ → Dc W T c) j ∈ F (1 - j) := by
    intro j hj
    rw [htop j hj]
    exact Submodule.mem_top
  rw [graded_class_decomposition F g (-hi) (1 - lo) hlow' hhigh']
  exact Submodule.sum_mem _ fun j _ => hsingle _ j rfl _ _
end Formalism.MainNotions.N.Ln03.K8
