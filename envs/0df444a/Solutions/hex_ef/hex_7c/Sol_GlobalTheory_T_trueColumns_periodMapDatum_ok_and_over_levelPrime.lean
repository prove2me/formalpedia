-- Prove2me | solution 1 for GlobalTheory.T.trueColumns_periodMapDatum_ok_and_over_levelPrime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:27.94946+00:00
-- url     : https://prove2.me/submissions/46820b0b-be01-4a8d-ad7c-26c4131e4c06

import Mathlib
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_9f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrimeStatement
import Theorems.hex_6c.hex_65.Thm_Formalism_HermitianLatticesTheory_final_autFinite
import Theorems.hex_ed.hex_33.Thm_Formalism_L2_Col_Deco_Lsh_act
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_8a.hex_2a.Thm_Formalism_L2_Col_DecoSet_finite_reps
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_97.hex_b1.Thm_Formalism_L2_Col_diagEmb_injective
import Theorems.hex_21.hex_ac.Thm_Formalism_L2_Col_hStd_isSymm
import Theorems.hex_0a.hex_aa.Thm_Formalism_L2_Col_hStd_pos
import Theorems.hex_e7.hex_b6.Thm_Formalism_L2_Col_piT_dvd_of_mem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs
import Theorems.hex_b1.hex_66.Thm_Formalism_L2_Col_posStar_of_ok
import Theorems.hex_d8.hex_34.Thm_Formalism_L2_Col_spread_shiftW
import Theorems.hex_65.hex_c8.Thm_Formalism_L2_Col_toGLm_mem_UJ
import Theorems.hex_aa.hex_74.Thm_Formalism_L2_Col_toGLm_mulVec
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_c8.hex_1a.Thm_GlobalTheory_Mem_Base_wts_isOk
import Theorems.hex_67.hex_a3.Thm_GlobalTheory_Mem_Col2_PerLaw_perIn_over
import Theorems.hex_68.hex_93.Thm_GlobalTheory_Mem_Col2_PerLaw_piT_notMem_Q
import Theorems.hex_9c.hex_0b.Thm_GlobalTheory_Mem_Col2_PerLaw_pref_m
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_Mem_Col2_extUH_last
import Theorems.hex_4b.hex_f2.Thm_GlobalTheory_Mem_Col2_iniH_extUH
import Theorems.hex_37.hex_eb.Thm_GlobalTheory_Mem_Col2_levQX_finiteIndex
import Theorems.hex_c4.hex_ad.Thm_GlobalTheory_Mem_Col2_levQX_root
import Theorems.hex_7f.hex_97.Thm_GlobalTheory_Mem_Col2_levQ_chr_apply
import Theorems.hex_e8.hex_d0.Thm_GlobalTheory_Mem_Col2_levQ_grp_idx
import Theorems.hex_00.hex_ff.Thm_GlobalTheory_Mem_Col2_lev_lam_congr
import Theorems.hex_d0.hex_f2.Thm_GlobalTheory_Mem_Col2_pref_prefRep
import Theorems.hex_89.hex_18.Thm_GlobalTheory_Mem_Col2_stabAut_inj
import Theorems.hex_2e.hex_22.Thm_GlobalTheory_Mem_Col2_stepY_eq_one
import Theorems.hex_12.hex_83.Thm_GlobalTheory_Mem_Col2_stepY_gam
import Theorems.hex_48.hex_73.Thm_GlobalTheory_Mem_Col2_sumE_inj
import Theorems.hex_85.hex_02.Thm_GlobalTheory_Mem_Col2_tilFr_deco
import Theorems.hex_94.hex_68.Thm_GlobalTheory_Mem_Col2_tilFr_smul
import Theorems.hex_80.hex_c3.Thm_GlobalTheory_Mem_Col2_tilH_Lsh
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
import Theorems.hex_ff.hex_1b.Thm_GlobalTheory_TopStep_extGH_apply
import Theorems.hex_f0.hex_7f.Thm_GlobalTheory_TopStep_extUH_val
import Theorems.hex_95.hex_98.Thm_GlobalTheory_TopStep_redGL_extI
import Theorems.hex_57.hex_16.Thm_GlobalTheory_TopStep_redGL_of_prinCong
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace Formalism.BasicNotions
open NumberField
end Formalism.BasicNotions
end
end
section
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
end Formalism.L2.Col
end
end
section
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
namespace Base
variable (B : Base)
end Base
end
end GlobalTheory.Mem
end
section
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
namespace Base
variable (B : Base)
end Base
end
end GlobalTheory.Mem
end
section
open Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem
namespace GlobalTheory.Mem.Col2
end GlobalTheory.Mem.Col2
end
section
open Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem
namespace GlobalTheory.Mem.Col2
end GlobalTheory.Mem.Col2
end
section
open Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem
namespace GlobalTheory.Mem.Col2
end GlobalTheory.Mem.Col2
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Norm
end Norm
end Formalism.L2.Col
end
end
section
noncomputable section
section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
section DGam
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end DGam
end GlobalTheory.Mem.Col2
end
end
end
section
noncomputable section
section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
section StepOk
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop)
theorem stepY_fin_orb (hX : X.Ok) (hI : ∀ b P, (Θ b P).H.FiniteIndex)
    (hy : ∀ N, Submodule.IsLattice X.E N → (y.ys N).Finite) (b : β) :
    Finite (MulAction.orbitRel.Quotient ((stepY ST y β Λ Θ pref).G b) ((stepY ST y β Λ Θ pref).D b)) := by
  obtain ⟨s, hs, hrep⟩ := DecoSet.finite_reps (ST := ST) (SG := SG) (n := n) (posStar_of_ok hX)
  have := levQ_grp_idx (Θ b) (hI b)
  let cl : (stepY ST y β Λ Θ pref).D b →
    MulAction.orbitRel.Quotient ((stepY ST y β Λ Θ pref).G b) ((stepY ST y β Λ Θ pref).D b) := Quotient.mk _
  have hcl : ∀ (g : (stepY ST y β Λ Θ pref).G b) p, cl (g • p) = cl p := fun g p => Quotient.sound ⟨g, rfl⟩
  have key : ∀ d0 : DecoSet X.E n ST SG, (cl '' {p | p.1.1.deco = d0}).Finite := by
    intro d0
    rcases Set.eq_empty_or_nonempty {p : (stepY ST y β Λ Θ pref).D b | p.1.1.deco = d0} with h | ⟨p0, hp0⟩
    · rw [h, Set.image_empty]
      exact Set.finite_empty
    · have hp0' : p0.1.1.deco = d0 := hp0
      subst hp0'
      have : Finite (y.ys p0.1.1.deco.1.N) := hy _ p0.1.1.deco.2.lat
      let φ : (GLQ X.E n Q ⧸ (Θ b).grp) × (y.ys p0.1.1.deco.1.N) → (stepY ST y β Λ Θ pref).D b := fun a =>
        ⟨(⟨(p0.1.1.deco, fun P => p0.1.1.fr P * (a.1.out P).1), fun P x => (p0.1.1.2 P _).trans ((a.1.out P).2 x)⟩, a.2.1), a.2.2⟩
      refine (Set.finite_range (cl ∘ φ)).subset ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp' : p.1.1.deco = p0.1.1.deco := hp
      let c : GLQ X.E n Q := fun P => ⟨(p0.1.1.fr P)⁻¹ * p.1.1.fr P, fun x => by
        have h1 := p0.1.1.2 P ((p0.1.1.fr P)⁻¹ (p.1.1.fr P x))
        have h2 := p.1.1.2 P x
        have h3 : p0.1.1.1.2 P ((p0.1.1.fr P)⁻¹ (p.1.1.fr P x)) = p.1.1.fr P x := LinearEquiv.apply_symm_apply _ _
        rw [h3] at h1
        have h4 : p.1.1.1.1 = p0.1.1.1.1 := hp'
        rw [h4] at h2
        exact h1.symm.trans h2⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (Θ b).grp c
      refine ⟨(QuotientGroup.mk c, ⟨p.1.2, hp' ▸ p.2⟩), ?_⟩
      refine (hcl ((1, 1, k) : FrmG (Λ b) (Θ b)) _).symm.trans (congrArg cl ?_)
      refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ (funext fun P => ?_))) (Set.image_id _))
      · exact (one_smul (UF X.E n × GLG X.E n SG) p0.1.1.deco).trans hp'.symm
      · show (1 : Sp X.E n ≃ₗ[X.E] Sp X.E n) * (p0.1.1.fr P * ((Quotient.out (QuotientGroup.mk c : GLQ X.E n Q ⧸ (Θ b).grp)) P).1) *
          ((k.1 P)⁻¹).1 = p.1.1.fr P
        rw [hk]
        show (1 : Sp X.E n ≃ₗ[X.E] Sp X.E n) * (p0.1.1.fr P * (((p0.1.1.fr P)⁻¹ * p.1.1.fr P) * (k.1 P).1)) *
          ((k.1 P).1)⁻¹ = p.1.1.fr P
        group
  rw [← Set.finite_univ_iff]
  refine (hs.biUnion fun d0 _ => key d0).subset ?_
  intro q _
  induction q using Quotient.inductionOn with
  | h p =>
    obtain ⟨d0, hd0, g, hg⟩ := hrep p.1.1.deco
    refine Set.mem_biUnion hd0 ⟨(((g⁻¹, 1, 1) : FrmG (Λ b) (Θ b)) : (stepY ST y β Λ Θ pref).G b) • p, ?_, hcl _ _⟩
    show ((g⁻¹, 1) : UF X.E n × GLG X.E n SG) • p.1.1.deco = d0
    rw [hg, smul_smul, Prod.mk_mul_mk, inv_mul_cancel, one_mul]
    exact one_smul _ d0
end StepOk
end GlobalTheory.Mem.Col2
end
end
end
section
noncomputable section
section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
section StepOk
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop)
theorem stepY_ok (hX : X.Ok) (hI : ∀ b P, (Θ b P).H.FiniteIndex)
    (hr : ∀ b P g, ∃ m : ℕ, 0 < m ∧ (Θ b P).lam g ^ m = 1)
    (hy : ∀ N, Submodule.IsLattice X.E N → (y.ys N).Finite) : (stepY ST y β Λ Θ pref).Ok where
  fin_orb := stepY_fin_orb y β Λ Θ pref hX hI hy
  fin_stab b p :=
    haveI := autO_finite (posStar_of_ok hX) p.1.1.deco.2.lat
    Finite.of_injective _ (stabAut_inj y β Λ Θ pref b p)
  unit b g := by
    have h : Formalism.UG.cT (starRingEnd X.E) (toGLm X.E n g.1.1 : Matrix (Fin n) (Fin n) X.E) * (1 : Matrix (Fin n) (Fin n) X.E) *
      (toGLm X.E n g.1.1 : Matrix (Fin n) (Fin n) X.E) = 1 := toGLm_mem_UJ g.1
    rw [Matrix.mul_one] at h
    exact h
  root b g := by
    have h1 : IsOfFinOrder ((Λ b).chr g.2.1) := MonoidHom.isOfFinOrder _ (isOfFinOrder_of_finite _)
    have h2 : IsOfFinOrder ((Θ b).chr g.2.2) := by
      rw [show (Θ b).chr g.2.2 = ∏ P, (Θ b P).lam (piProj (fun P => (Θ b P).H) P g.2.2) from
        piChar_apply (fun P => (Θ b P).H) (fun P => (Θ b P).lam) g.2.2]
      exact Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one
        fun P _ => isOfFinOrder_iff_pow_eq_one.2 (hr b P _)
    exact isOfFinOrder_iff_pow_eq_one.1 (h1.mul h2)
  lsh_smul b g p x := by
    rw [stepY_gam]
    show _ ∈ (p.1.1.deco.1.act g.1.1 g.2.1.1).Lsh ↔ _
    rw [Deco.Lsh_act _ g.1.2, mem_gmap, LinearEquiv.symm_apply_apply]
  lsh_lat b p := p.1.1.deco.2.Lsh_lattice
  stab_inj b g p h h1 := stepY_eq_one y β Λ Θ pref b g p h
    (Subtype.ext ((toGLm X.E n).injective (h1.trans (map_one _).symm)))
end StepOk
end GlobalTheory.Mem.Col2
end
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.PerLaw
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
theorem stX_ok (a : I.ι) : (I.stX a).Ok :=
  stepY_ok (Ys.triv B.fields _) Unit (fun _ => rowTyG I.Ch I.Ps) (fun _ => levQX B.R I.sel (I.tup a)) (fun _ => True)
    (base_fields_primes_ok B X).1 (fun _ => levQX_finiteIndex I.sel (I.tup a))
    (fun _ P g => (levQX_root (R := B.R) I.sel (I.tup a) P).imp fun _ hm => ⟨hm.1, hm.2 g⟩) fun _ _ => Set.finite_singleton _
end GlobalTheory.Mem.Col2.PerLaw
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section XStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
variable (P : LevFam X.E X.K R.r Pr.vGs)
section TilF
variable (hPr : Pr.Ok) (u : Pr.Word) (hQ : ∀ P : QE sel (mu : Chr X.F X.E X.K), Pr.piT u ∉ P.1.asIdeal)
include hPr hQ
end TilF
end XStep
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.PerLaw
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
theorem til_deco (h : I.Ok) (u : B.Word) (a : I.ι) (b : (I.perIn u a).S'.β) (p : (I.stX a).D b) :
    ((I.perIn u a).til b p).1.1.deco = DecoSet.tilH (N_m_succ B.R) ((B.primes X).piT u) p.1.1.deco :=
  tilF_deco I.sel (I.tup a) (base_fields_primes_ok B X).2.1 u (piT_notMem_Q h u a) p.1.1
end GlobalTheory.Mem.Col2.PerLaw
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Norm
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
end Norm
end Formalism.L2.Col
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Diag
variable {κ K : Type} [CommRing κ] [Field K] {N n : ℕ}
variable (h : n ≤ N) (l : Lev κ K n)
end Diag
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Diag
variable {κ K : Type} [CommRing κ] [Field K] {N n : ℕ}
variable (h : n ≤ N) (l : Lev κ K n)
end Diag
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
end Top
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
theorem chrG_extTop (g : FrmG (rowTyG Ch P) (levQX R sel mu)) :
    ((topLev Ch sel mu cst P).levG R.m).chr (extTop Ch sel mu cst P g).2.1 = (rowTyG Ch P).chr g.2.1 := by
  rw [LevFam.chr_apply, LevFam.chr_apply]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hg := g.2.1.2 w (Set.mem_univ w)
  have h := (diagEmb_mem_levDiag (Nat.sub_le _ 1) (rowTyG Ch P w) _).2 hg
  exact (lev_lam_congr (congrFun (topLev_levG_m Ch sel mu cst P) w) (extGH_apply (N_m_succ R) g.2.1.1 w) _ h).trans
    (levDiag_lam _ _ rfl h hg)
end Top
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Lev
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ}
end Lev
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Cong
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {N n : ℕ}
variable (hN : N = n + 1) (P : HeightOneSpectrum (𝓞 E)) (c : ℕ) (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
end Cong
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Cong
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {N n : ℕ}
variable (hN : N = n + 1) (P : HeightOneSpectrum (𝓞 E)) (c : ℕ) (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
variable {P}
end Cong
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Cong
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {N n : ℕ}
variable (hN : N = n + 1) (P : HeightOneSpectrum (𝓞 E)) (c : ℕ) (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
variable {P}
end Cong
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
end Top
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
theorem chrQ_extTop (g : FrmG (rowTyG Ch P) (levQX R sel mu)) :
    ((topLev Ch sel mu cst P).levQ R.m).chr (extTop Ch sel mu cst P g).2.2 = (levQX R sel mu).chr g.2.2 := by
  have key : ∀ (Θ : LevQFam X.E X.K (R.N R.m) (QE sel (mu : Chr X.F X.E X.K))) (_ : Θ = levQTop R sel mu (topDep R cst.M))
      (h : extQ X.E (N_m_succ R) _ g.2.2.1 ∈ Θ.grp), Θ.chr ⟨_, h⟩ = (levQX R sel mu).chr g.2.2 := by
    rintro _ rfl h
    rw [levQ_chr_apply, levQ_chr_apply]
    exact Finset.prod_congr rfl fun Q _ => levCong_lam_extI _ _ _ (h Q (Set.mem_univ Q)) (g.2.2.2 Q (Set.mem_univ Q))
  exact key _ (topLev_levQ_m Ch sel mu cst P) _
end Top
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
theorem chr_extTop (g : FrmG (rowTyG Ch P) (levQX R sel mu)) :
    ((topLev Ch sel mu cst P).levG R.m).chr (extTop Ch sel mu cst P g).2.1 *
      ((topLev Ch sel mu cst P).levQ R.m).chr (extTop Ch sel mu cst P g).2.2 = (stepX Ch sel mu P).chr () g := by
  rw [chrG_extTop, chrQ_extTop]
  rfl
end Top
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
theorem extQ_injective : Function.Injective (extQ E hN Q) := fun _ _ h =>
  funext fun P => Subtype.ext (sumE_inj hN (congrArg Subtype.val (congrFun h P)))
end Til
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
theorem incl_extTop (g : FrmG (rowTyG Ch P) (levQX R sel mu)) : FrmG.incl _ _ (extTop Ch sel mu cst P g) =
    (extUH (N_m_succ R) g.1, extGH (N_m_succ R) g.2.1.1, extQ X.E (N_m_succ R) _ g.2.2.1) := rfl
end Top
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
theorem extTop_injective : Function.Injective (extTop Ch sel mu cst P) := by
  intro a b h
  have e := congrArg (FrmG.incl _ _) h
  rw [incl_extTop, incl_extTop, Prod.mk.injEq, Prod.mk.injEq] at e
  refine Prod.ext (Subtype.ext (sumE_inj (N_m_succ R) (t := 1) ?_)) (Prod.ext (Subtype.ext (funext fun w => ?_))
    (Subtype.ext (extQ_injective _ e.2.2)))
  · rw [← extUH_val, ← extUH_val, e.1]
  · have := congrFun e.2.1 w
    rw [extGH_apply, extGH_apply] at this
    exact diagEmb_injective _ this
end Top
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section XStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
variable (P : LevFam X.E X.K R.r Pr.vGs)
section TilF
variable (hPr : Pr.Ok) (u : Pr.Word) (hQ : ∀ P : QE sel (mu : Chr X.F X.E X.K), Pr.piT u ∉ P.1.asIdeal)
include hPr hQ
set_option synthInstance.maxHeartbeats 200000
theorem tilF_smul (a : UF X.E (R.N R.m - 1) × GLG X.E (R.N R.m - 1) Pr.vGs × GLQ X.E (R.N R.m - 1) (QE sel (mu : Chr X.F X.E X.K)))
    (p : XPt Pr R sel mu) :
    tilF sel mu u (a • p) = ((extUH (N_m_succ R) a.1, extGH (N_m_succ R) a.2.1, extQ X.E (N_m_succ R) _ a.2.2) :
      UF X.E (R.N R.m) × GLG X.E (R.N R.m) Pr.vGs × GLQ X.E (R.N R.m) (QE sel (mu : Chr X.F X.E X.K))) • tilF sel mu u p :=
  tilFr_smul _ (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u) hQ a p
end TilF
end XStep
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
section Til
variable (hPr : Pr.Ok) (u : Pr.Word) (hQ : ∀ Q : QE sel (mu : Chr X.F X.E X.K), Pr.piT u ∉ Q.1.asIdeal)
include hPr hQ
theorem tilF_extTop (g : FrmG (rowTyG Ch P) (levQX R sel mu)) (p : XPt Pr R sel mu) :
    tilF sel mu u (g • p) = extTop Ch sel mu cst P g • tilF sel mu u p := tilF_smul sel mu hPr u hQ (FrmG.incl _ _ g) p
end Til
end Top
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Per
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (P : LevFam X.E X.K R.r Pr.vGs)
variable (R)
end Per
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Per
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (P : LevFam X.E X.K R.r Pr.vGs)
theorem topPt_val (u : Pr.Word) (p : PtY (Pr.vT u) Pr.vGs (QE sel (mu : Chr X.F X.E X.K)) (ysAt R sel mu cst R.m)) :
    topPt sel mu cst u p.1.1 = p := by
  have h := p.2
  rw [congrArg (fun y => y.ys p.1.1.deco.1.N) (ysAt_m R sel mu cst)] at h
  exact Subtype.ext (Prod.ext rfl (Eq.symm h))
end Per
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.PerLaw
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
set_option maxHeartbeats 1600000
theorem perIn_ok (h : I.Ok) (u : B.Word) (a : I.ι) : (I.perIn u a).Ok where
  step := stX_ok a
  til_smul _ g p := Subtype.ext (Prod.ext
    (tilF_extTop I.Ch I.sel (I.tup a) (I.cst a) I.Ps (base_fields_primes_ok B X).2.1 u (piT_notMem_Q h u a) g p.1.1)
    (Set.image_empty _).symm)
  ext_inj _ := extTop_injective I.Ch I.sel (I.tup a) (I.cst a) I.Ps
  gam_ini _ g x := (congrArg (iniH (N_m_succ B.R)) (toGLm_mulVec (extUH (N_m_succ B.R) g.1).1 x)).trans
    ((iniH_extUH _ g.1 x).trans (toGLm_mulVec g.1.1 _).symm)
  gam_last _ g x := (congrFun (toGLm_mulVec (extUH (N_m_succ B.R) g.1).1 x) _).trans (extUH_last _ g.1 x)
  chr_ext _ g := chr_extTop I.Ch I.sel (I.tup a) (I.cst a) I.Ps g
  tz_ne := by
    have hPr := (base_fields_primes_ok B X).2.1
    show star (((B.primes X).piT u : 𝓞 B.fields.E) : B.fields.E) ≠ 0
    rw [star_ne_zero]
    intro h
    have h1 : (B.primes X).piT u = 0 := RingOfIntegers.ext h
    have h2 := hPr.piT_norm u
    rw [h1, zero_mul] at h2
    exact (hPr.T_prime u).ne_zero (by exact_mod_cast h2.symm)
  Lsh_til b p x := by
    have hPr := (base_fields_primes_ok B X).2.1
    show x ∈ ((I.perIn u a).til b p).1.1.deco.1.Lsh ↔ _
    rw [til_deco h u a b p]
    exact tilH_Lsh _ p.1.1.deco (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u)
      (fun P => decoFin_mem_of_mem_divs P.2) (piT_dvd_of_mem (base_fields_primes_ok B X).1 hPr u) x
  rep_til b p := by
    obtain ⟨d, hd⟩ := (pref_m u a _ _).1 (@pref_prefRep _ _ _ ((I.stp0 u a B.R.m).actD _)
      (I.pref u a B.R.m (idxTop I.sel (I.tup a) (I.idx a))) ((I.perIn u a).til b p) ((pref_m u a _ _).2 ⟨p.1.1, rfl⟩))
    exact ⟨(), trivPt _ _ _ _ _ d, (topPt_val I.sel (I.tup a) (I.cst a) u _).symm.trans
      (congrArg (topPt I.sel (I.tup a) (I.cst a) u) hd)⟩
  H_idx _ := (inferInstance : (⊤ : Subgroup _).FiniteIndex)
  H_rat _ g := ⟨g, Subgroup.mem_top _, rfl⟩
end GlobalTheory.Mem.Col2.PerLaw
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.PerLaw
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
theorem perIn_laws : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok →
    ∀ u a, (I.perIn u a).Ok ∧ (I.perIn u a).Over (I.atIn u a) :=
  fun _ h u a => ⟨perIn_ok h u a, perIn_over h u a⟩
end GlobalTheory.Mem.Col2.PerLaw
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ u a, (I.perIn u a).Ok ∧ (I.perIn u a).Over (I.atIn u a) := by
  first | exact @GlobalTheory.Mem.Col2.PerLaw.perIn_laws | exact GlobalTheory.Mem.Col2.PerLaw.perIn_laws | (intros; apply GlobalTheory.Mem.Col2.PerLaw.perIn_laws <;> assumption)
