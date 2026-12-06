-- Prove2me | solution 1 for GlobalTheory.LvT.Built.IsTerm.kerIsTerm_of_muqUnit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:36:47.989991+00:00
-- url     : https://prove2.me/submissions/6f823abb-ae0c-44dd-9a88-c885c8e5041d

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_46.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeUnit
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationFinOrderApply
import Definitions.hex_82.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingIsGoodCyclotomicInvariantReferenceLatti
import Definitions.hex_60.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VolqExistsPow
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadPrimeNormPrimeNeLevelPrime
import Theorems.hex_09.hex_da.Thm_GlobalTheory_ColPeriod_awayAt_inFr
import Theorems.hex_f2.hex_44.Thm_GlobalTheory_ColPeriod_exists_of_mem_mulLat
import Theorems.hex_5e.hex_c9.Thm_GlobalTheory_ColPeriod_isFrames_frsF
import Theorems.hex_5e.hex_d7.Thm_GlobalTheory_LvT_Built_IsTerm_exists_local
import Theorems.hex_ee.hex_c7.Thm_GlobalTheory_LvT_Built_IsTerm_exists_place
import Theorems.hex_cc.hex_2e.Thm_GlobalTheory_LvT_Built_IsTerm_frsF_eq
import Theorems.hex_19.hex_7d.Thm_GlobalTheory_LvT_Built_IsTerm_localization_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.IsTerm
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
open GlobalTheory.ColPeriod GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
theorem solution (W : Wts X Pr.Word R) (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S)
    (hL : L.Ok Ch sel mu cst G m2) (hU : MuqUnit cst R u) {i : ℕ} (hi : i < R.m) (A : Formalism.L2.Ker.Amb X) :
    KerIsTerm W Ch sel mu cst L A u i := by
  classical
  intro b b' p p'
  obtain ⟨Φ, hΦ⟩ := exists_local hX hPr hsel hS hL hU hi b b'
  have hA := fun P w hw => awayAt_inFr (isFrames_frsF p.1.1 P) (isFrames_frsF p'.1.1 P) ((hΦ p p').2 P w hw)
  refine ⟨fun x => if x ∈ divLat (cAof sel mu cst) (homAt (rowSG Pr sel mu) p.1.1.deco.1.N p'.1.1.deco.1.N) then
      ∏ P, Φ P ((frsF sel mu p.1.1 P).symm (repY p.1.2)) ((frsF sel mu p'.1.1 P).symm (repY p'.1.2))
        (inFr (frsF sel mu p.1.1 P) (frsF sel mu p'.1.1 P) x) else 0,
    ⟨fun x hx => ?_, fun x y hy => ?_⟩, fun w hw x => ?_, isFrames_frsF p.1.1, isFrames_frsF p'.1.1, fun q q' hq hq' => ?_⟩
  · by_contra h
    exact hx (if_neg h)
  · obtain ⟨w, hw⟩ := exists_place X.K (hPr.T_prime u)
    have hy' : y ∈ divLat (cAof sel mu cst) (homAt (rowSG Pr sel mu) p.1.1.deco.1.N p'.1.1.deco.1.N) := by
      obtain ⟨z, hz, rfl⟩ := hy
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz)
    refine if_congr (Submodule.add_mem_iff_left _ hy') (Finset.prod_congr rfl fun P _ => ?_) rfl
    have hdv : qOf P.1 ^ cst.B ∣ cBof sel mu cst u :=
      Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ P)) _) _
    obtain ⟨z, hz, rfl⟩ := exists_of_mem_mulLat hdv hy P.2
    rw [Nat.cast_pow]
    exact (hA P w hw).2 x z hz
  · dsimp only
    split_ifs
    · rw [map_prod]
      exact Finset.prod_le_one' fun P _ => (hA P w hw).1 x
    · simp
  · unfold kAt GlobalTheory.KerT.term GlobalTheory.KerT.ker kerOf latSum
    rw [frsF_eq hX hPr hsel hS hq, frsF_eq hX hPr hsel hS hq']
    refine finsum_congr fun z => ?_
    generalize Function.surjInv _ z = x
    obtain ⟨x, hx⟩ := x
    have hx' : x ∈ divLat (cAof sel mu cst) (homAt (rowSG Pr sel mu) p.1.1.deco.1.N p'.1.1.deco.1.N) := by
      intro P hP y hy
      rw [localization_eq hX hPr hsel hS hq.1 ⟨P, hP⟩] at hy
      rw [localization_eq hX hPr hsel hS hq'.1 ⟨P, hP⟩]
      exact hx P (Finset.mem_union_right _ hP) y hy
    dsimp only
    rw [if_pos hx', (hΦ q q').1, frsF_eq hX hPr hsel hS hq, frsF_eq hX hPr hsel hS hq', ← hq.2.2.2, ← hq'.2.2.2]
