-- Prove2me | solution 1 for Formalism.MainNotions.N.KOrb.eps_eq_chiQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:46:19.398723+00:00
-- url     : https://prove2.me/submissions/ef9cd04c-c379-4cd9-add4-cd8787e77eba

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Theorems.hex_1c.hex_e7.Thm_Formalism_MainNotions_N_KOrb_prim_pow_eq
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_54.Thm_Formalism_MainNotions_N_KHf_eK_apply
import Theorems.hex_4e.hex_dc.Thm_Formalism_MainNotions_N_K_Topo_isCyc_eps
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_26.hex_17.Thm_ReciprocityTheory_ChartRestriction_T2_GlobAlg_mem_OL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Module Formalism.MainNotions.N.KHf Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))
namespace Formalism.MainNotions.N.KOrb
theorem _root_.solution (g : Br.G D.nbr i w hw) :
    ((eK (D.nbr i w hw) (algebraMap (D.nd.O i) (FractionRing (D.nd.O i))
      ((epsU D.nd i ((Br.iota D.nbr i w hw g : _) : GE D.nd) : (D.nd.O i)ˣ) : D.nd.O i)) :
        Br.LLw (D.nbr i w hw)) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) =
      algebraMap ℚ_[D.nd.l i] (Formalism.BasicNotions.Loc.Om (D.nd.l i))
        (((D.loc (D.nd.l i)).χQ (g : Formalism.BasicNotions.Loc.GQ (D.nd.l i)) : ℚ_[D.nd.l i]ˣ) : ℚ_[D.nd.l i]) := by
  have hp : (D.nd.l i).Prime := Fact.out
  let ψ : D.nd.O i →+* Formalism.BasicNotions.Loc.Om (D.nd.l i) :=
    ((D.nbr i w hw).LL.1.val.toRingHom).comp
      (((Formalism.BasicNotions.Loc.OL (D.nbr i w hw).LL).val.toRingHom).comp (D.nbr i w hw).eO.toRingHom)
  have hψ1 : ∀ c : D.nd.O i, ‖ψ c‖ ≤ 1 := fun c =>
    (ReciprocityTheory.ChartRestriction.T2.GlobAlg.mem_OL (D.nbr i w hw).LL _).1 ((D.nbr i w hw).eO c).2
  have hL : ∀ c : D.nd.O i, ((eK (D.nbr i w hw) (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) c) :
      Br.LLw (D.nbr i w hw)) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) = ψ c := by
    intro c
    rw [eK_apply, Br.toLLK_alg]
    rfl
  rw [hL]
  set h : GE D.nd := ((Br.iota D.nbr i w hw g : _) : GE D.nd) with hh
  set X : ℚ_[D.nd.l i] := (((D.loc (D.nd.l i)).χQ (g : Formalism.BasicNotions.Loc.GQ (D.nd.l i)) : ℚ_[D.nd.l i]ˣ) : ℚ_[D.nd.l i]) with hX
  set y0 : D.nd.O i := ((epsU D.nd i h : (D.nd.O i)ˣ) : D.nd.O i) with hy0
  have hl : ‖((D.nd.l i : ℕ) : Formalism.BasicNotions.Loc.Om (D.nd.l i))‖ = ((D.nd.l i : ℕ) : ℝ)⁻¹ := by
    have h1 := PadicAlgCl.norm_extends (D.nd.l i) ((D.nd.l i : ℕ) : ℚ_[D.nd.l i])
    rw [Padic.norm_p, map_natCast] at h1
    exact h1
  have hint : ∀ q : ℤ, ‖((q : ℤ) : Formalism.BasicNotions.Loc.Om (D.nd.l i))‖ ≤ 1 := by
    intro q
    have h1 := PadicAlgCl.norm_extends (D.nd.l i) ((q : ℤ) : ℚ_[D.nd.l i])
    rw [map_intCast] at h1
    rw [h1]
    exact Padic.norm_int_le_one q
  have key : ∀ m : ℕ, ‖ψ y0 - algebraMap ℚ_[D.nd.l i] (Formalism.BasicNotions.Loc.Om (D.nd.l i)) X‖ ≤
      (((D.nd.l i : ℕ) : ℝ)⁻¹) ^ m := by
    intro m
    haveI : IsAlgClosed D.nd.Om := IsAlgClosure.isAlgClosed D.host.E
    haveI : CharZero D.nd.Om := charZero_of_injective_algebraMap (algebraMap D.host.E D.nd.Om).injective
    have hk : D.nd.l i ^ m ≠ 0 := pow_ne_zero _ hp.ne_zero
    haveI : NeZero (D.nd.l i ^ m) := ⟨hk⟩
    haveI : NeZero ((D.nd.l i ^ m : ℕ) : D.nd.Om) := ⟨Nat.cast_ne_zero.2 hk⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot D.nd.Om (D.nd.l i ^ m)
    obtain ⟨a, hga, hamod⟩ := K.Topo.isCyc_eps i h m ζ hζ.pow_eq_one
    obtain ⟨b, hXb, hgb⟩ := (D.loc (D.nd.l i)).χQ_cyc (g : Formalism.BasicNotions.Loc.GQ (D.nd.l i)) m ((D.nbr i w hw).j ζ)
      (by rw [← map_pow, hζ.pow_eq_one, map_one])
    have hcomm := (D.nbr i w hw).e_comm (Br.iota D.nbr i w hw g) ζ
    have hei : (D.nbr i w hw).e (Br.iota D.nbr i w hw g) = g := MulEquiv.apply_symm_apply _ g
    rw [hei] at hcomm
    have hab : ((D.nbr i w hw).j ζ) ^ a = ((D.nbr i w hw).j ζ) ^ b := by
      rw [← hgb, hcomm, ← map_pow]
      congr 1
      exact hga.symm
    obtain ⟨q, hq⟩ := prim_pow_eq hk (hζ.map_of_injective (D.nbr i w hw).j.injective) hab
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hamod
    have hy0' : ψ y0 = (a : Formalism.BasicNotions.Loc.Om (D.nd.l i)) + ψ y * ((D.nd.l i : ℕ) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) ^ m := by
      have : y0 = (a : D.nd.O i) + y * ((D.nd.l i : ℕ) : D.nd.O i) ^ m := by rw [hy]; ring
      rw [this, map_add, map_mul, map_pow, map_natCast, map_natCast]
    have hq' : ((b : ℕ) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) - (a : Formalism.BasicNotions.Loc.Om (D.nd.l i)) =
        ((D.nd.l i : ℕ) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) ^ m * (q : Formalism.BasicNotions.Loc.Om (D.nd.l i)) := by
      have := congrArg (Int.cast : ℤ → Formalism.BasicNotions.Loc.Om (D.nd.l i)) hq
      push_cast at this
      exact this
    have hsplit : ψ y0 - algebraMap ℚ_[D.nd.l i] (Formalism.BasicNotions.Loc.Om (D.nd.l i)) X =
        (-(((D.nd.l i : ℕ) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) ^ m * (q : Formalism.BasicNotions.Loc.Om (D.nd.l i))) +
          ψ y * ((D.nd.l i : ℕ) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) ^ m) +
        algebraMap ℚ_[D.nd.l i] (Formalism.BasicNotions.Loc.Om (D.nd.l i)) ((b : ℚ_[D.nd.l i]) - X) := by
      rw [hy0', ← hq', map_sub, map_natCast]
      ring
    have hB : ∀ z : Formalism.BasicNotions.Loc.Om (D.nd.l i), ‖z‖ ≤ 1 →
        ‖z * ((D.nd.l i : ℕ) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) ^ m‖ ≤ (((D.nd.l i : ℕ) : ℝ)⁻¹) ^ m := by
      intro z hz
      rw [norm_mul, norm_pow, hl]
      exact mul_le_of_le_one_left (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hz
    have h1 : ‖-(((D.nd.l i : ℕ) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) ^ m * (q : Formalism.BasicNotions.Loc.Om (D.nd.l i)))‖ ≤
        (((D.nd.l i : ℕ) : ℝ)⁻¹) ^ m := by
      rw [norm_neg, mul_comm]
      exact hB _ (hint q)
    have h2 := hB (ψ y) (hψ1 y)
    have h3 : ‖algebraMap ℚ_[D.nd.l i] (Formalism.BasicNotions.Loc.Om (D.nd.l i)) ((b : ℚ_[D.nd.l i]) - X)‖ ≤
        (((D.nd.l i : ℕ) : ℝ)⁻¹) ^ m := by
      rw [PadicAlgCl.norm_extends, norm_sub_rev, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact hXb
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h3)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have hl1 : (1 : ℝ) < ((D.nd.l i : ℕ) : ℝ) := by exact_mod_cast hp.one_lt
  by_contra hne
  have hpos : 0 < ‖ψ y0 - algebraMap ℚ_[D.nd.l i] (Formalism.BasicNotions.Loc.Om (D.nd.l i)) X‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ hl1)
  exact absurd (key m) (not_le.2 hm)
end Formalism.MainNotions.N.KOrb
