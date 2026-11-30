-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.jj_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:49:59.465141+00:00
-- url     : https://prove2.me/submissions/fb1ff487-a636-4cbd-a43e-d0bef9782ed1

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_0f.hex_f7.Thm_Formalism_MainNotions_LiftingTheory_frobenius_pow_uniformizer_factorisation
import Theorems.hex_b7.hex_0c.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_hs_le_h
import Theorems.hex_10.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_two_h_lt
import Theorems.hex_d4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_KL_ps_mem
import Theorems.hex_c9.hex_50.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_M_pos
import Theorems.hex_8c.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_smul
import Theorems.hex_2a.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_phij_pi0pow
import Theorems.hex_96.hex_b2.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_ps_mem
import Theorems.hex_91.hex_62.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_uniformizer_mem_delta_invariants


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution [IsDomain O] (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O))) (h5 : 5 ≤ PD.p)
    (A : ArcP n) (hA : A.OK) (a : ZMod n) (e : ℕ) (T : LocLat G Qp LL O) (c' : ZMod n)
    {x : W.DD T} (hx : Formalism.MainNotions.LiftingTheory.InNΔi W T c' x) :
    InFP W T c' e (W.π₀ * abelian₂ W A a e ^ 2) (((W.φD T) ^ e) (W.π₀ ^ A.M PD.p • x)) := by
  have hπ := Formalism.MainNotions.UnusedSlot80.UnivC.uniformizer_mem_delta_invariants W
  have hM : 2 * A.h ≤ (PD.p - 1) * A.M PD.p := (Formalism.MainNotions.UnusedSlot80.ArcC.two_h_lt A h5).le
  have h1 := Relay2.phij_pi0pow W T c' hπ (Formalism.MainNotions.LiftingTheory.frobenius_pow_uniformizer_factorisation W hR) e (2 * A.h) (A.M PD.p) hM hx
  have hM1 := Relay2.M_pos A PD.p
  let t : LetA O n := W.π₀ ^ (A.M PD.p - 1) *
    ∏ s ∈ Finset.range e, ps W s ^ (2 * A.h - 2 * A.Hs a e s)
  have ht : t ∈ W.AΔ := W.AΔ.mul_mem (W.AΔ.pow_mem hπ _)
    (W.AΔ.prod_mem fun s _ => W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.UnivC.ps_mem W s) _)
  have hJ : Formalism.MainNotions.LiftingTheory.JJ W e (2 * A.h) (A.M PD.p) = (W.π₀ * abelian₂ W A a e ^ 2) * t := by
    unfold Formalism.MainNotions.LiftingTheory.JJ abelian₂
    have e1 : W.π₀ ^ A.M PD.p = W.π₀ * W.π₀ ^ (A.M PD.p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hM1]
    have e2 : ∏ k ∈ Finset.range e, Formalism.MainNotions.LiftingTheory.pk W k ^ (2 * A.h) =
        (∏ s ∈ Finset.range e, ps W s ^ A.Hs a e s) ^ 2 *
          ∏ s ∈ Finset.range e, ps W s ^ (2 * A.h - 2 * A.Hs a e s) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hs := Formalism.MainNotions.UnusedSlot80.ArcC.hs_le_h A hA a e s
      rw [← pow_mul, ← pow_add]
      show ps W s ^ (2 * A.h) = _
      congr 1
      omega
    rw [e1, e2]
    ring
  obtain ⟨y, hy, hxy⟩ := h1
  refine ⟨t • y, Relay2.Pp_smul W T c' e ht y hy, ?_⟩
  rw [hxy, hJ, mul_smul]
end Formalism.MainNotions.UnusedSlot80.UnivF
