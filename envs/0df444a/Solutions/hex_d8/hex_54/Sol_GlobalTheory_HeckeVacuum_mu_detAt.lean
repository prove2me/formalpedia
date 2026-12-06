-- Prove2me | solution 1 for GlobalTheory.HeckeVacuum.mu_detAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:39:49.694477+00:00
-- url     : https://prove2.me/submissions/2dfdb4c7-ab62-4639-99bd-bdfdb102ac9c

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Theorems.hex_ae.hex_21.Thm_GlobalTheory_HeckeVacuum_twist_places_base
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9d.hex_7e.Thm_GlobalTheory_ExportSeries_idemAt_eq
import Theorems.hex_02.hex_3a.Thm_GlobalTheory_ExportSeries_idem_eq
import Theorems.hex_ef.hex_cd.Thm_GlobalTheory_HeckeDetChar_chi_detAt
import Theorems.hex_f0.hex_d9.Thm_GlobalTheory_T_heckeChar_trivial_on_idempotentIntegralUnits
import Theorems.hex_e4.hex_0e.Thm_GlobalTheory_T_levelCharacters_ramification_levelPlaces
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
open GlobalTheory.VecInv
variable {T0 : Type} {L : LevCh D T0} {μ0 : T0}
variable (hL : L.Is μ0) (i : Fin D.R.m) {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {sS : D.what₂.Tau → Matrix (Fin (Vc D i).rank) (Fin (Vc D i).rank) ℂ}
  {sT : D.what₂.Tau → Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) ℂ} {f₀ f : WO (Vc D i) (Wc D i) → ℂ}
  {om : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (WO (Vc D i) (Wc D i) → ℂ)}
  (hv : IsThPVecOf ψ θ (Vc D i) (Wc D i) sS sT (L.ΛV i) (L.ΛW i) (L.βV i) (L.βW i) L.Pg (L.Q μ0) (L.xiR μ0) f₀ f)
include hL hv
namespace GlobalTheory.HeckeVacuum
theorem _root_.solution {P : Pl D.host.E} (hoff : Bridge.SplitOff P (L.Pg : Set (Pl D.host.E))) {V : HSp D} {k : ℕ} {α : GA D V}
    (hα : IsHeckeAt V P k α) {e : AE D} (hP : IsIdemAt e P) :
    ((L.mu μ0 ((i : ℕ) + 1) (detAt e hP.1.1 V α) : Circle) : ℂ) = (((L.C.mu0 i).val P : ℂˣ) : ℂ) ^ k := by
  obtain ⟨-, e₀, he, -⟩ := hv
  rw [twist_places_base hL, @Finset.union_empty _ (_)] at he
  have hz : IsDetAt (GlobalTheory.ExportSeries.idemAt P) V α (detAt e hP.1.1 V α) := by
    rw [GlobalTheory.ExportSeries.idemAt_eq hP]; exact isDetAt_detAt _ _ _ _
  have u1 : GlobalTheory.ExportSeries.UnramOutside (L.mu0 ((i : ℕ) + 1)) L.Pg := by
    unfold GlobalTheory.ExportSeries.UnramOutside
    rw [GlobalTheory.ExportSeries.idem_eq he]
    exact GlobalTheory.T.heckeChar_trivial_on_idempotentIntegralUnits D _ _ _ e₀ (hL.mu0 i) he (GlobalTheory.T.levelCharacters_ramification_levelPlaces D T0 L μ0 hL μ0 i).2.2.2
  have u2 : GlobalTheory.ExportSeries.UnramOutside (L.xi μ0) L.Pg := by
    unfold GlobalTheory.ExportSeries.UnramOutside
    rw [GlobalTheory.ExportSeries.idem_eq he]
    exact GlobalTheory.T.heckeChar_trivial_on_idempotentIntegralUnits D _ _ _ e₀ (hL.xi μ0) he fun _ _ _ => by rw [hL.xi_base]; exact fun _ _ => rfl
  have e0 : ((L.mu μ0 ((i : ℕ) + 1) (detAt e hP.1.1 V α) : Circle) : ℂ) =
      (L.mu0 ((i : ℕ) + 1) (detAt e hP.1.1 V α) : Circle) * (L.xi μ0 (detAt e hP.1.1 V α) : Circle) := rfl
  rw [e0, GlobalTheory.HeckeDetChar.chi_detAt (hL.mu0 i) u1 ⟨e₀, he⟩ hoff hα hz,
    GlobalTheory.HeckeDetChar.chi_detAt (hL.xi μ0) u2 ⟨e₀, he⟩ hoff hα hz, hL.xi_base,
    show Formalism.L2.Host.HChar.val (1 : Formalism.L2.Host.HChar D.host.E) P = 1 from rfl, Units.val_one, one_pow, mul_one]
end GlobalTheory.HeckeVacuum
