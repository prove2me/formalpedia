-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.stepY_fin_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:48:13.300481+00:00
-- url     : https://prove2.me/submissions/4ece4eee-e15e-4e76-a602-964cb6d3c55a

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_e8.hex_d0.Thm_GlobalTheory_Mem_Col2_levQ_grp_idx
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_8a.hex_2a.Thm_Formalism_L2_Col_DecoSet_finite_reps
import Theorems.hex_b1.hex_66.Thm_Formalism_L2_Col_posStar_of_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hX : X.Ok) (hI : ∀ b P, (Θ b P).H.FiniteIndex)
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
end GlobalTheory.Mem.Col2
