-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcC.arc_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:45:51.356498+00:00
-- url     : https://prove2.me/submissions/0bb1095f-bb60-4fdd-b4e5-1f9dad51dcb1

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Theorems.hex_23.hex_c0.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_Pp_letter
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_9d.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_prod
import Theorems.hex_7e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_qpow
import Theorems.hex_21.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_EE_of_UPi
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_64.hex_a1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_smul_cancel
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow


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
theorem _root_.solution (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (hsat : Formalism.MainNotions.ArcLiftingSetup.SATcore W)
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)))
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c' : ZMod n) (e : ℕ)
    (hup : ∀ y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c' e,
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c' + (e : ZMod n)) 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • y))
    (x : W.DD T) (hx : Formalism.MainNotions.ArcLiftingSetup.InFP W T c' e 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • x))
    (hk : ∃ k : ℕ, Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c' + (e : ZMod n)) 1 (Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • x)) :
    Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c' + (e : ZMod n)) 1 x := by
  set Λ : LetA O n := Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e with hΛdef
  obtain ⟨y, hyP, hyx⟩ := hx
  rw [one_smul] at hyx
  obtain ⟨z, hzN, -, hzy⟩ := hup y hyP
  have hΛ2 : (Λ * Λ) • x ∈ W.NΔ T := by
    rw [mul_smul, hyx, hzy, one_smul]; exact hzN
  obtain ⟨k, w, hwN, -, hwk⟩ := hk
  have hPi : Λ ∈ Formalism.MainNotions.ArcLiftingSetup.PiPs W :=
    Submonoid.prod_mem _ fun s _ => Submonoid.pow_mem _
      (Submonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self s))) _
  obtain ⟨x', hx'N, hxx'⟩ := hsat hCA T 1 (Λ * Λ) hT (Submonoid.one_mem _)
    (Submonoid.mul_mem _ hPi hPi) x hΛ2 ⟨k, w, hwN, hwk⟩
  rw [one_smul] at hxx'
  obtain ⟨h3, h6⟩ := SatW.ring_clauses W hR
  have hU : SatW.UPi PD.p Λ :=
    SatW.UPi.prod _ _ fun s _ => (SatW.UPi_qpow W h3 h6 s).pow _
  have hlet : Λ • ((letE (c' + (e : ZMod n)) : LetA O n) • x) = Λ • x := by
    rw [smul_comm, hyx, Pp_letter W T c' e y hyP]
  have hxa := SatW.smul_cancel W T (SatW.isUnit_EE_of_UPi W hU) hlet
  exact ⟨x, by rw [hxx']; exact hx'N, hxa, (one_smul _ _).symm⟩
end Formalism.MainNotions.UnusedSlot80.ArcC
