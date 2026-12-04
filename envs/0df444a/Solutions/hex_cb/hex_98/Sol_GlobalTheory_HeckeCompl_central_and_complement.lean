-- Prove2me | solution 1 for GlobalTheory.HeckeCompl.central_and_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:19:50.983262+00:00
-- url     : https://prove2.me/submissions/65865a94-d721-4ac8-8117-2882a9d081ad

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralHeckeElementExists
import Theorems.hex_14.hex_54.Thm_GlobalTheory_HeckeCompl_hecke_one
import Theorems.hex_9b.hex_41.Thm_GlobalTheory_HeckeCompl_exists_unif
import Theorems.hex_79.hex_ba.Thm_GlobalTheory_HeckeCompl_exists_loc
import Theorems.hex_24.hex_03.Thm_GlobalTheory_HeckeCompl_exists_central
import Theorems.hex_0e.hex_58.Thm_GlobalTheory_HeckeCompl_exists_reps
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_b8.hex_91.Thm_GlobalTheory_IdemPrime_exists_isIdemAt
import Theorems.hex_b6.hex_26.Thm_GlobalTheory_LevSplit_lev_split
import Theorems.hex_11.hex_e2.Thm_GlobalTheory_MovedIdem_exists_isIdemAt
import Theorems.hex_d9.hex_4a.Thm_GlobalTheory_SplitPlace_exists_reps
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_T_involution_spherical_hecke_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.HeckeCompl
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt LamHat)
open Formalism.IndefR.Bridge (IsDC)
open scoped Matrix
variable {D : D7} {V : HSp D}
variable {P : HeightOneSpectrum (𝓞 D.host.E)} {e : Formalism.L2.Theta.AE D}
namespace GlobalTheory.HeckeCompl
theorem _root_.solution : ∀ {D : D7} (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ) (L : LevDat D.host.E ℂ V.rank) (PP : Pl D.host.E), IsBaseFrame V β Λ N → ((N : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal → (∀ P', P' ∈ L.Pg ∨ P' ∈ L.Q → P' ≠ PP ∧ ¬ IsConjPl P' PP) → Bridge.SplitOff PP ∅ → ∃ z : GA D V, (∀ g, Commute z g) ∧ IsHeckeAt V PP V.rank z ∧ ∀ k ≤ V.rank, ∃ (α : GA D V) (R R' : Finset (GA D V)), IsHeckeAt V PP k α ∧ IsHeckeAt V PP (V.rank - k) (z * α⁻¹) ∧ Bridge.IsDC (levG V β L) α⁻¹ R ∧ Bridge.IsDC (levG V β L) α R' ∧ R.card = R'.card := by
  intro D V β Λ N L P hβ hN hL hP
  obtain ⟨e, he⟩ := GlobalTheory.MovedIdem.exists_isIdemAt P hP.1
  obtain ⟨ϖ, h1, h2⟩ := exists_unif P
  have hϖ : (ϖ : D.host.E) ≠ 0 := fun e0 => h2 (by rw [show ϖ = 0 from Subtype.ext e0]; exact zero_mem _)
  obtain ⟨S, hS, -, hc⟩ := exists_loc V he
  obtain ⟨l1, -, l3⟩ := (GlobalTheory.LevSplit.lev_split V β Λ N L hβ).2 P e _ (Or.inl ⟨he, rfl⟩) hN hL
  obtain ⟨hθ, hrep, hel⟩ := GlobalTheory.T.involution_spherical_hecke_anti V P e he
  obtain ⟨ζ, hcom, hco⟩ := exists_central V he hϖ
  refine ⟨ζ, hcom, ⟨e, ϖ, he, h1, h2, ?_⟩, fun k hk => ?_⟩
  · have := hco 0 (Nat.zero_le _) 1 (hecke_one he.1.1 ϖ)
    rwa [Nat.sub_zero, inv_one, mul_one] at this
  · obtain ⟨α, hα⟩ := (hel ϖ h1 h2).1 k hk
    obtain ⟨R, R', h⟩ := exists_reps (J := levG V β L) (K := KsphC V ∅) (T := SuppAt e V) hS l1 (fun k hk => by
      obtain ⟨x, hx, y, hy, s1, s2, e1⟩ := l3 k hk
      exact ⟨x, hx, y, hy, s1, fun g hg => hc g hg y s2, e1⟩) hθ (fun g hg => by
      obtain ⟨R, r1, r2, r3⟩ := hrep g hg
      exact ⟨R, r1, fun γ hγ => (r2 γ hγ).2, r3⟩) hα.2.1
    exact ⟨α, R, R', ⟨e, ϖ, he, h1, h2, hα⟩, ⟨e, ϖ, he, h1, h2, hco k hk α hα⟩, h⟩
end GlobalTheory.HeckeCompl
