-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcC.arc_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:10:23.921596+00:00
-- url     : https://prove2.me/submissions/2d63037c-94b0-4e75-b02b-4f026777714f

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Theorems.hex_36.hex_68.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_prod_q_eqE
import Theorems.hex_95.hex_8e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_lam_mem_A__201674a60459
import Theorems.hex_35.hex_ed.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_hw_le_hs
import Theorems.hex_cf.hex_de.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_iter_down
import Theorems.hex_63.hex_10.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_span_pow_le
import Theorems.hex_4b.hex_cb.Thm_Formalism_MainNotions_WachCoordinates_Br_average
import Theorems.hex_68.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow___2514f0850fd6
import Theorems.hex_7f.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3
import Theorems.hex_4e.hex_73.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_smul_mem_N__dcd61c9ecbaa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.ArcC
theorem _root_.solution [NeZero n] (hs : W.s = 1) (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O))) (T : LocLat G Qp LL O)
    (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T (fun i => Mw A.G₀ A.S A.η (A.ty i)) (fun i => Hw A.G₀ A.S A.η (A.ty i)))
    (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (hΔ : IsUnit ((W.DelF.card : ℕ) : O))
    (c' : ZMod n) (hc' : c' ∈ A.cuts) (e : ℕ) (x : W.DD T)
    (hx : Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c' + (e : ZMod n)) 1 x) :
    Formalism.MainNotions.ArcLiftingSetup.InFP W T c' e 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • x) := by
  set a : ZMod n := c' + (e : ZMod n) with ha
  set Λ : LetA O n := Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A a e with hΛdef
  obtain ⟨y, hyN, hya, rfl⟩ := hx
  rw [one_smul]
  have hyl : y ∈ W.Nl T a := ⟨y, hyN.1, by rw [LinearMap.smul_apply, LinearMap.id_apply]; exact hya⟩
  have h1 := iter_down W hs T h5 a e y hyl
  rw [show a - (e : ZMod n) = c' by rw [ha]; ring] at h1
  set Pe : LetA O n := ∏ s ∈ Finset.range e, ((W.φA ^ s) W.q) ^ Hw A.G₀ A.S A.η (A.ty (a - (s : ZMod n)))
    with hPe
  set Rs : LetA O n := ∏ s ∈ Finset.range e, ((W.φA ^ s) W.q) ^
    (A.Hs a e s - Hw A.G₀ A.S A.η (A.ty (a - (s : ZMod n)))) with hRs
  obtain ⟨u, hu, hue⟩ := prod_q_eqE W hR e (fun s => A.Hs a e s)
  have hsplit : ∏ s ∈ Finset.range e, ((W.φA ^ s) W.q) ^ A.Hs a e s = Rs * Pe := by
    rw [hRs, hPe, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs' => ?_
    have := hw_le_hs A hA c' hc' e s (Finset.mem_range.1 hs')
    rw [← ha] at this
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨u', hu'⟩ := hu.exists_left_inv
  have hΛ : Λ = u' * (Rs * Pe) := by
    calc Λ = u' * (u * Λ) := by rw [← mul_assoc, hu', one_mul]
      _ = u' * (Rs * Pe) := by rw [← hsplit, hue]; rfl
  have h2 : Λ • y ∈ Submodule.span (LetA O n) (((W.φD T) ^ e) '' (W.Nl T c' : Set (W.DD T))) := by
    rw [hΛ, mul_smul, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h1)
  obtain ⟨⟨r, b, hb, huniq, -⟩, -⟩ := hmod
  have h3 := span_pow_le W T b (fun z hz => (huniq z hz).exists) c' e h2
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun (LetA O n)).1 h3
  have hbΔ : ∀ j, Formalism.MainNotions.LiftingTheory.InNΔi W T c' ((letE c' : LetA O n) • b j) := fun j =>
    ⟨PhiPowers.smul_mem_NΔ W T (SatPW.letE_mem_AΔ W c') (hb j),
      ⟨b j, (hb j).1, by rw [LinearMap.smul_apply, LinearMap.id_apply]⟩⟩
  obtain ⟨d, hd, hzd⟩ := average hΔ cc (fun j => ((W.φD T) ^ e) ((letE c' : LetA O n) • b j))
    (fun j δ hδ => φD_pow_Δ W T (hbΔ j).1.2 e δ hδ)
    (fun δ hδ => (PhiPowers.smul_mem_NΔ W T (lam_mem_AΔ W hR.1 A a e) hyN).2 δ hδ) hcc.symm
  refine ⟨∑ j, d j • ((W.φD T) ^ e) ((letE c' : LetA O n) • b j), ?_, by rw [one_smul]; exact hzd⟩
  exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.subset_closure ⟨d j, hd j, _, hbΔ j, rfl⟩
end Formalism.MainNotions.UnusedSlot80.ArcC
