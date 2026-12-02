-- Prove2me | solution 1 for UpperTheory.exists_bijective_cohomologyClass_product_adjunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:44:56.764949+00:00
-- url     : https://prove2.me/submissions/e0c06922-b0b2-4756-9d30-2d30bc130356

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_15.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsBijectiveCohomologyClassProductAdjunction
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_T_etaleCochainEvalOnSimplex_differential_values
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc
namespace UpperTheory.Adj
section Gen
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
private theorem classes {K L K' L' : CochainComplex C ℤ}
    (e : ∀ n, Cochain K L n ≃+ Cochain K' L' n)
    (he : ∀ (n m : ℤ) (_ : n + 1 = m) (α : Cochain K L n), δ n m (e n α) = e m (δ n m α)) (n : ℤ) :
    ∃ Θ : CohomologyClass K L n →+ CohomologyClass K' L' n, Function.Bijective Θ ∧
      ∀ γ : Cocycle K L n, ∃ β : Cocycle K' L' n,
        Θ (CohomologyClass.mk γ) = CohomologyClass.mk β ∧ β.1 = e n γ.1 := by
  have hc : ∀ γ : Cocycle K L n, δ n (n + 1) (e n γ.1) = 0 := fun γ => by
    rw [he n _ rfl, (Cocycle.mem_iff n (n + 1) rfl γ.1).1 γ.2, map_zero]
  let f : Cocycle K L n → Cocycle K' L' n := fun γ => Cocycle.mk (e n γ.1) (n + 1) rfl (hc γ)
  let Θ : CohomologyClass K L n →+ CohomologyClass K' L' n :=
    CohomologyClass.descAddMonoidHom
      (AddMonoidHom.mk' (fun γ => CohomologyClass.mk (f γ)) (fun a b => by
        rw [← CohomologyClass.mk_add]
        congr 1
        exact Cocycle.ext (map_add (e n) a.1 b.1)))
      (by
        rintro ⟨b, hb⟩ ⟨n', hn', β, rfl⟩
        change CohomologyClass.mk _ = 0
        rw [CohomologyClass.mk_eq_zero_iff]
        exact ⟨n', hn', e n' β, he n' n hn' β⟩)
  have hΘ : ∀ γ, Θ (CohomologyClass.mk γ) = CohomologyClass.mk (f γ) := fun γ =>
    CohomologyClass.descAddMonoidHom_cohomologyClass _ _ γ
  refine ⟨Θ, ⟨?_, ?_⟩, fun γ => ⟨f γ, hΘ γ, rfl⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨γ, rfl⟩ := x.mk_surjective
    rw [hΘ, CohomologyClass.mk_eq_zero_iff] at hx
    obtain ⟨n', hn', β, hβ⟩ := hx
    rw [CohomologyClass.mk_eq_zero_iff]
    refine ⟨n', hn', (e n').symm β, (e n).injective ?_⟩
    rw [← he n' n hn', AddEquiv.apply_symm_apply]
    exact hβ
  · intro x
    obtain ⟨β, rfl⟩ := x.mk_surjective
    have h0 : δ n (n + 1) ((e n).symm β.1) = 0 := by
      apply (e (n + 1)).injective
      rw [← he n _ rfl, AddEquiv.apply_symm_apply, (Cocycle.mem_iff n (n + 1) rfl β.1).1 β.2, map_zero]
    refine ⟨CohomologyClass.mk (Cocycle.mk _ (n + 1) rfl h0), ?_⟩
    rw [hΘ]
    congr 1
    exact Cocycle.ext (AddEquiv.apply_symm_apply (e n) β.1)
end Gen
private theorem map_face {A B : Spc} (f : A ⟶ B) {p : ℕ} {U : Scheme.{0}} (x : Sx A (p + 1) U) (i : Fin (p + 2)) :
    (x.face i).map f = (x.map f).face i :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (SimplexCategory.δ i).op) (op U)) x
end UpperTheory.Adj
noncomputable section
namespace UpperTheory.Adj
variable {R : Type} [CommRing R] {W : Scheme.{0}} {E : Spc}
private theorem fst_face {p : ℕ} {U : Scheme.{0}} (y : Sx (sch.obj W ⨯ E) (p + 1) U) (i : Fin (p + 2)) :
    fstW (y.face i) = fstW y := map_face prod.fst y i
private theorem snd_face {p : ℕ} {U : Scheme.{0}} (y : Sx (sch.obj W ⨯ E) (p + 1) U) (i : Fin (p + 2)) :
    sndE (y.face i) = (sndE y).face i := map_face prod.snd y i
private theorem map_sec_res {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (a : Sec F U) :
    Sec.map φ (Sec.res g a) = Sec.res g (Sec.map φ a) := by
  have := φ.hom.naturality g.op
  exact congrArg (fun f => f.hom a) this
private theorem upL_d (I : Cx R) {T : Scheme.{0}} (g : T ⟶ W) (s t : ℤ) (a : Sec ((Bc W I).X s) T) :
    Sec.map (I.d s t) (upL I g s a) = upL I g t (Sec.map ((Bc W I).d s t) a) :=
  map_sec_res (I.d s t) (prod.lift g (𝟙 T)) (show Sec (I.X s) (W ⨯ T) from a)
private theorem up_δ {I : Cx R} {n m : ℤ} (hm : n + 1 = m) (α : Cochain ((chains R).obj E) (Bc W I) n) :
    δ n m (up α) = up (δ n m α) := by
  apply ev_ext'
  intro p t ht T y
  rw [ev_up]
  cases p with
  | zero =>
    obtain rfl : m = t := by simpa using ht
    refine ((GlobalTheory.T.etaleCochainEvalOnSimplex_differential_values R hm (up α) T).1 y).trans ?_
    rw [(GlobalTheory.T.etaleCochainEvalOnSimplex_differential_values R hm α T).1 (sndE y), ev_up, upL_d]
  | succ p =>
    have hs : -((p + 1 : ℕ) : ℤ) + n = t - 1 := by omega
    refine ((GlobalTheory.T.etaleCochainEvalOnSimplex_differential_values R hm (up α) T).2 p (t - 1) t hs ht y).trans ?_
    rw [(GlobalTheory.T.etaleCochainEvalOnSimplex_differential_values R hm α T).2 p (t - 1) t hs ht (sndE y), map_add, ev_up, upL_d]
    congr 1
    simp only [Units.smul_def, map_zsmul, map_sum, ev_up, fst_face, snd_face]
end UpperTheory.Adj
end
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc
namespace UpperTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (W : Scheme.{0}) (I : Cx R) (E : Spc) (n : ℤ),
        ∃ Θ : CohomologyClass ((chains R).obj E) (Bc W I) n →+ CohomologyClass ((chains R).obj (sch.obj W ⨯ E)) I n,
          Function.Bijective Θ ∧ ∀ γ : Cocycle ((chains R).obj E) (Bc W I) n,
            ∃ β : Cocycle ((chains R).obj (sch.obj W ⨯ E)) I n, Θ (CohomologyClass.mk γ) = CohomologyClass.mk β ∧
              ∀ (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (T : Scheme.{0}) (y : Sx (sch.obj W ⨯ E) p T),
                ev β.1 p s h T y = Sec.res (prod.lift (show T ⟶ W from y.map prod.fst) (𝟙 T))
                  (show Sec (I.X s) (W ⨯ T) from ev γ.1 p s h T (y.map prod.snd)) := by
  intro R _ W I E n
  obtain ⟨Θ, hb, h⟩ := UpperTheory.Adj.classes (fun n => UpperTheory.Adj.upE W I E n)
    (fun n m hm α => UpperTheory.Adj.up_δ hm α) n
  refine ⟨Θ, hb, fun γ => ?_⟩
  obtain ⟨β, h1, h2⟩ := h γ
  refine ⟨β, h1, fun p s hs T y => ?_⟩
  rw [h2]
  exact UpperTheory.Adj.ev_up γ.1 p s hs T y
end UpperTheory
